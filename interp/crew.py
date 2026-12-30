"""The branches of a `parallel` that wait for each other, for a channel or for a Mutex. One runs at a time, so the interpreter always gives the same answer."""
from __future__ import annotations

import collections
import threading

from interp.library import Resource

STACK = 64 << 20


class _Over(BaseException):
    """Another branch has stopped the program."""


class _Branch:
    def __init__(self):
        self.turn, self.done = threading.Semaphore(0), False
        self.until, self.stuck = None, None  # what it waits for; what makes the error to report if that never comes
        self.held, self.wants = 0, None  # how many Mutexes it holds; the one it waits for


class Crew:
    """Whose turn it is. A branch gives its turn away where it has to wait, and only there."""

    def __init__(self):
        self.now, self.waiting, self.failed, self.depth = _Branch(), collections.deque(), None, 0

    def run(self, works):
        """Runs all of them, and comes back when the last one has ended."""
        branches = [self._start(work) for work in works]
        self.depth += 1
        self._pass_on(lambda: all(b.done for b in branches), None)
        self.depth -= 1
        if self.failed:
            self._stop()

    def wait(self, until, stuck):
        """Lets the others run until this holds. `stuck()` is the error if it never will."""
        if not until():
            self._pass_on(until, stuck)
            if self.failed:
                self._stop()

    def lock(self, mutex, error):
        """Takes a Mutex for the branch whose turn it is. `error(text)` makes the error to report."""
        me = self.now
        if mutex.holder is me:
            raise error("this thread holds this Mutex already")
        if me.held:  # who holds one and wants another lets the others come as far: if their orders cross, they meet here
            self._pass_on(lambda: True, None)
            if self.failed:
                self._stop()

        me.wants, at = mutex, mutex.holder
        while at and at.wants:  # whoever closes a circle says so at once, so there is none among the others
            at = at.wants.holder
            if at is me:
                raise error("this waits for ever: another thread holds this Mutex, and waits for one that this thread holds. "
                            "Lock them in the same order everywhere")
        self.wait(lambda: mutex.holder is None, lambda: error("this waits for ever: the thread that holds this Mutex waits too"))
        me.wants, mutex.holder = None, me
        me.held += 1

    def unlock(self, mutex):
        mutex.holder.held -= 1
        mutex.holder = None

    def _stop(self):
        """Only the outermost thread reports what went wrong; the others end."""
        if self.depth:
            raise _Over
        why, self.failed = self.failed, None
        raise why

    def _start(self, work):
        branch = _Branch()

        def body():
            branch.turn.acquire()
            try:
                if not self.failed:
                    work()
            except _Over:
                pass
            except BaseException as why:
                self.failed = self.failed or why
            branch.done = True
            self._next().turn.release()
        usual = threading.stack_size(STACK)
        try:
            threading.Thread(target=body, daemon=True).start()
        finally:
            threading.stack_size(usual)
        self.waiting.append(branch)
        return branch

    def _pass_on(self, until, stuck):
        me = self.now
        me.until, me.stuck = until, stuck
        self.waiting.append(me)
        following = self._next()
        if following is not me:
            following.turn.release()
            me.turn.acquire()

    def _next(self):
        """The branch that goes on now. If each of them waits, the program has failed, and all of them end."""
        while True:
            for _ in range(len(self.waiting)):
                branch = self.waiting.popleft()
                if branch.until is None or branch.until() or self.failed and branch.stuck:
                    self.now, branch.until = branch, None
                    return branch
                self.waiting.append(branch)
            self.failed = next(b.stuck for b in reversed(self.waiting) if b.stuck)()


class Channel(Resource):
    def __init__(self, vm, room):
        super().__init__(vm, 0, 2)
        self.room, self.items, self.closed = room, collections.deque(), False

    def free(self):
        for item in self.items:
            self.vm.destroy(item)
        self.items.clear()
        super().free()


def evaluate(vm, op, args, node, some):
    """`chan_new`, `chan_send`, `chan_receive`, `chan_close`"""
    if op == "chan_new":
        if not args[0]:
            raise vm._runtime_error("a channel needs room for at least one value", node)
        return Channel(vm, args[0])
    channel, crew = args[0], vm.crew

    def wait(until):
        crew.wait(until, lambda: vm._runtime_error("this waits for ever: the channel is never closed, "
                                                   "or nobody else sends to it or receives from it", node))
    if op == "chan_close":
        channel.closed = True
        return None
    if op == "chan_send":
        wait(lambda: channel.closed or len(channel.items) < channel.room)
        if channel.closed:
            raise vm._runtime_error("this channel is closed: nothing can be sent any more", node)
        channel.items.append(args[1])
        return None
    wait(lambda: channel.closed or channel.items)
    return some(channel.items.popleft()) if channel.items else some()
