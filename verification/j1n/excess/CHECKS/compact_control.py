"""Corrupt a lift without changing any cusp boundary, using two parallel edges."""

from pathlib import Path
from runpy import run_path


def check():
    library = run_path(str(Path(__file__).with_name('principal.py')))
    section = library['sections']
    require = library['need']
    surface = library['Surface'](11, ())
    parallel = next((left, right) for right, later in enumerate(surface.boundaries)
                    for left, earlier in enumerate(surface.boundaries[:right]) if earlier == later)
    cycle = [int(index == parallel[0]) - int(index == parallel[1]) for index in range(len(surface.chords))]
    require(any(cycle) and not any(surface.boundary(cycle)), 'control cycle is not a nonzero compact cycle')
    original = section.__globals__['trial']

    def corrupted(target):
        chains, boundary = original(target)
        for row, coefficient in zip(chains, cycle, strict=True):
            row[0] += coefficient
        require(surface.boundary([row[0] for row in chains])[1:] == [row[0] for row in boundary],
                'planted compact chain changed the boundary')
        return chains, boundary

    section.__globals__['trial'] = corrupted
    try:
        section(surface)
    except ValueError as error:
        require(str(error) == 'Hecke does not preserve proposed section', 'unexpected refusal: ' + str(error))
        print('REJECT boundary-preserving compact perturbation:', error)
    else:
        raise ValueError('accepted a non-Eisenstein section with correct boundary')
    finally:
        section.__globals__['trial'] = original


if __name__ == '__main__':
    check()
