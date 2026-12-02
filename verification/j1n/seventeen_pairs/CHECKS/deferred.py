"""Load an upstream calculation only when a named entry is used."""

from functools import lru_cache
from pathlib import Path
from runpy import run_path


@lru_cache(None)
def load(name):
    return run_path(str(Path(__file__).with_name(name)))


class Deferred:
    def __init__(self, filename, section=None):
        self.filename, self.section = filename, section

    def __getitem__(self, name):
        module = load(self.filename)
        return (module if self.section is None else module[self.section])[name]
