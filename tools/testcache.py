"""Imported first by the tests: the checker's cache goes to a temporary folder, not ~/.cache (written by Claude)."""
import atexit
import os
import shutil
import tempfile

FOLDER = tempfile.mkdtemp(prefix="wmfs-test-cache-")
os.environ["XDG_CACHE_HOME"] = FOLDER
atexit.register(shutil.rmtree, FOLDER, True)
