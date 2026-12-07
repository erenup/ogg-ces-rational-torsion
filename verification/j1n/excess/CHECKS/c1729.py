"""Level 1729: the weight image W(T^S) for the eight subgroups S with c = 1 (Theorem C.11 a))."""

import argparse
from itertools import product
from pathlib import Path
from runpy import run_path


SUPPORT = run_path(str(Path(__file__).with_name('support.py')))
evaluate, need = SUPPORT['evaluate'], SUPPORT['need']
PRIMES = (7, 13, 19)
ROOTS = (3, 2, 2)
ORDERS = (3, 3, 9)


def subgroups():
    elements = tuple(product(*(range(n) for n in ORDERS)))
    trivial = frozenset({(0, 0, 0)})
    found = {trivial: ()}
    pending = [trivial]
    while pending:
        group = pending.pop()
        for v in elements:
            if v in group:
                continue
            larger = frozenset(tuple((a + k * b) % n for a, b, n in zip(u, v, ORDERS))
                               for u in group for k in range(9))
            if larger not in found:
                found[larger] = found[group] + (v,)
                pending.append(larger)
    return found


def has_c_one(group, mutation):
    if any(all(u[i] == 0 for u in group) for i in range(3)):
        return False
    if mutation == 'keep-roots':
        return True
    return not any(all(a and (3 * a) % n == 0 for a, n in zip(u, ORDERS)) for u in group)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutate', choices=('keep-roots', 'frobenius'))
    options = parser.parse_args()
    groups = subgroups()
    need(len(groups) == 50, 'number of subgroups of Z/3 x Z/3 x Z/9')
    chosen = sorted((len(group), sorted(group), basis) for group, basis in groups.items()
                    if has_c_one(group, options.mutate))
    need(sorted(order for order, _, _ in chosen) == [9] * 4 + [27] * 4, 'c = 1 for a number of subgroups other than eight')
    for order, _, basis in chosen:
        residues = [tuple(pow(root, a, p) for root, a, p in zip(ROOTS, u, PRIMES)) for u in basis]
        answer = evaluate(PRIMES, residues, False, options.mutate)
        need(answer == evaluate(PRIMES, residues, True, options.mutate), 'elimination orders disagree')
        size, rank, size_s, proper, levels, image = answer
        need(size_s == order and size == 647, 'wrong group order or compressed rank')
        need(image == 1, 'nonzero weight image')
        print(f'|S|={order} logarithm generators={list(basis)} residues mod 7,13,19={residues}; '
              f'fixed rank={rank}; orbit Smith valuations={levels}; weight image order={image}', flush=True)
    print('N=1729: 50 subgroups, c=1 for 8 of them, W(T^S)=0 for all 8')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(f'REFUSED: {error}') from error
