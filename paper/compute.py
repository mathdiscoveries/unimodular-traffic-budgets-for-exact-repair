"""Classify three- and four-node group families by exact minors."""

# Standard Library
from itertools import combinations

# First Party
from ouropen_emit import Emitter


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * det([r[:i] + r[i + 1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def census(n):
    nodes = tuple(range(n))
    groups = [s for k in range(2, n) for s in combinations(nodes, k)]
    # Encode the optional rows of each forbidden minor by a bit mask.
    forbidden = set()
    for size in range(2, n + 1):
        for rows in combinations(groups + [nodes], size):
            for cols in combinations(nodes, size):
                matrix = [[int(i in s) for i in cols] for s in rows]
                if abs(det(matrix)) > 1:
                    forbidden.add(sum(1 << groups.index(s)
                                      for s in rows if s != nodes))
                    break
    total = 1 << len(groups)
    good = sum(all(mask & f != f for f in forbidden)
               for mask in range(total))
    return good, total - good


def main():
    out = Emitter()
    for n, label in [(3, 'three'), (4, 'four')]:
        good, bad = census(n)
        out.emit(label + '_tu', good, note=f'TU families on {n} nodes')
        out.emit(label + '_bad', bad, note=f'Non-TU families on {n} nodes')
    out.save()


if __name__ == '__main__':
    main()
