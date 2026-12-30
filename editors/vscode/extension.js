// Starts `kaelo lsp` and carries its answers to the editor. It needs no other package.
"use strict"
const vscode = require("vscode")
const { spawn } = require("child_process")
const path = require("path")
const fs = require("fs")

const LANGUAGE = "kaelo"
const TRIES = 3 // so often it is started again after it ended by itself

let server, marks, log, leaving = false, tries = 0

class Server {
  constructor(python, compiler) {
    this.waiting = new Map()
    this.count = 0
    this.heard = Buffer.alloc(0)
    this.child = spawn(python, ["-B", compiler, "lsp"], { cwd: path.dirname(compiler), windowsHide: true })
    this.child.stdout.on("data", (data) => this.hear(data))
    this.child.stderr.on("data", (data) => log.append(data.toString()))
    this.child.stdin.on("error", () => {})
    this.child.on("error", (why) => this.ends(`cannot start '${python}': ${why.message}`))
    this.child.on("exit", (code) => this.ends(`'kaelo lsp' ended (${code})`))
  }

  ends(why) {
    if (this.over) return
    this.over = true
    for (const [answer] of this.waiting.values()) answer(null)
    this.waiting.clear()
    if (leaving) return
    log.appendLine(why)
    if (tries++ < TRIES) start()
    else vscode.window.showErrorMessage(`Kaelo: ${why}. See the output 'Kaelo', and the settings 'kaelo.python' and 'kaelo.compiler'.`)
  }

  send(message) {
    if (this.over) return
    const body = Buffer.from(JSON.stringify({ jsonrpc: "2.0", ...message }))
    this.child.stdin.write(Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]))
  }

  tell(method, params) { this.send({ method, params }) }

  ask(method, params) {
    if (this.over) return Promise.resolve(null)
    const id = ++this.count
    return new Promise((answer) => {
      this.waiting.set(id, [answer, method])
      this.send({ id, method, params })
    })
  }

  hear(data) {
    this.heard = Buffer.concat([this.heard, data])
    for (;;) {
      const head = this.heard.indexOf("\r\n\r\n")
      if (head < 0) return
      const size = Number(/content-length: *(\d+)/i.exec(this.heard.toString("ascii", 0, head))[1])
      if (this.heard.length < head + 4 + size) return
      const message = JSON.parse(this.heard.toString("utf8", head + 4, head + 4 + size))
      this.heard = this.heard.subarray(head + 4 + size)
      this.take(message)
    }
  }

  take(message) {
    if (message.method === "textDocument/publishDiagnostics") {
      tries = 0
      marks.set(vscode.Uri.parse(message.params.uri), message.params.diagnostics.map(mark))
    } else if (message.method === "window/logMessage") log.appendLine(message.params.message)
    else if (this.waiting.has(message.id)) {
      const [answer, method] = this.waiting.get(message.id)
      this.waiting.delete(message.id)
      if (message.error) log.appendLine(`${method}: ${message.error.message}`)
      answer(message.result ?? null)
    }
  }
}

const range = (r) => new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character)

function mark(d) {
  const made = new vscode.Diagnostic(range(d.range), d.message, d.severity - 1)
  made.source = d.source
  made.code = d.code
  return made
}

const about = (document) => ({ textDocument: { uri: document.uri.toString() } })
const at = (document, place) => ({ ...about(document), position: { line: place.line, character: place.character } })
const ours = (document) => document.languageId === LANGUAGE && document.uri.scheme === "file"
const opened = (document) => server.tell("textDocument/didOpen", { textDocument: { uri: document.uri.toString(), languageId: LANGUAGE, version: document.version, text: document.getText() } })

function start() {
  const settings = vscode.workspace.getConfiguration("kaelo")
  const packed = path.join(__dirname, "compiler.txt")
  const compiler = settings.get("compiler") || (fs.existsSync(packed) ? fs.readFileSync(packed, "utf8").trim() : path.join(__dirname, "..", "..", "kaelo.py"))
  server = new Server(settings.get("python") || "python", compiler)
  server.ask("initialize", { processId: process.pid, capabilities: {} })
  server.tell("initialized", {})
  vscode.workspace.textDocuments.filter(ours).forEach(opened)
}

exports.activate = (context) => {
  marks = vscode.languages.createDiagnosticCollection(LANGUAGE)
  log = vscode.window.createOutputChannel("Kaelo")
  leaving = false
  start()
  const files = { language: LANGUAGE, scheme: "file" }
  context.subscriptions.push(
    marks, log,
    vscode.workspace.onDidOpenTextDocument((d) => ours(d) && opened(d)),
    vscode.workspace.onDidChangeTextDocument((e) => ours(e.document) && e.contentChanges.length &&
      server.tell("textDocument/didChange", { ...about(e.document), contentChanges: [{ text: e.document.getText() }] })),
    vscode.workspace.onDidSaveTextDocument((d) => ours(d) && server.tell("textDocument/didSave", about(d))),
    vscode.workspace.onDidCloseTextDocument((d) => ours(d) && server.tell("textDocument/didClose", about(d))),
    vscode.languages.registerHoverProvider(files, { async provideHover(document, place) {
      const found = await server.ask("textDocument/hover", at(document, place))
      return found && new vscode.Hover(new vscode.MarkdownString(found.contents.value))
    } }),
    vscode.languages.registerDefinitionProvider(files, { async provideDefinition(document, place) {
      const found = await server.ask("textDocument/definition", at(document, place))
      return found && new vscode.Location(vscode.Uri.parse(found.uri), range(found.range))
    } }),
    vscode.languages.registerCompletionItemProvider(files, { async provideCompletionItems(document, place) {
      return ((await server.ask("textDocument/completion", at(document, place))) || []).map((x) => {
        const item = new vscode.CompletionItem(x.label, x.kind - 1)
        item.detail = x.detail
        return item
      })
    } }, "."),
    vscode.languages.registerDocumentFormattingEditProvider(files, { async provideDocumentFormattingEdits(document) {
      return ((await server.ask("textDocument/formatting", about(document))) || []).map((x) => vscode.TextEdit.replace(range(x.range), x.newText))
    } }),
  )
}

exports.deactivate = async () => {
  leaving = true
  await server.ask("shutdown", {})
  server.tell("exit", {})
}
