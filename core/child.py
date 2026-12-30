"""Programs that Kaelo starts for its user. They end when Kaelo does, also when somebody ends it by force."""
from __future__ import annotations

import os
import subprocess
from functools import lru_cache


def run(command, **options):
    """`subprocess.run` for a program that must not outlive this process."""
    _bind_to_this_process()
    return subprocess.run(list(map(str, command)), **options)


@lru_cache(maxsize=1)
def _bind_to_this_process():
    """On Windows a process does not end with the one that started it. A job object does that: this process is put into one, whoever it
    starts from now on is born in it, and when the last handle to it closes, all of them end. Nobody but this process has a handle."""
    if os.name != "nt":
        return
    import atexit
    import ctypes
    from ctypes import wintypes

    class Limits(ctypes.Structure):
        _fields_ = [("times", ctypes.c_int64 * 2), ("flags", wintypes.DWORD), ("sizes", ctypes.c_size_t * 2), ("processes", wintypes.DWORD),
                    ("affinity", ctypes.c_size_t), ("classes", wintypes.DWORD * 2), ("counters", ctypes.c_uint64 * 6), ("memory", ctypes.c_size_t * 4)]
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateJobObjectW.restype = kernel.GetCurrentProcess.restype = wintypes.HANDLE
    kernel.CreateJobObjectW.argtypes = [wintypes.LPVOID, wintypes.LPCWSTR]
    kernel.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, wintypes.LPVOID, wintypes.DWORD]
    kernel.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    job = kernel.CreateJobObjectW(None, None)

    def end_together(yes):
        limits = Limits(flags=0x2000 if yes else 0)  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        return kernel.SetInformationJobObject(job, 9, ctypes.byref(limits), ctypes.sizeof(limits))  # 9: the extended limits
    if job and end_together(True) and kernel.AssignProcessToJobObject(job, kernel.GetCurrentProcess()):
        atexit.register(end_together, False)  # what a program has started to stay may stay once Kaelo is through
