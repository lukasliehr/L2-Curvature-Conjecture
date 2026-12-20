"""Exact component checks for §§122 and 130 with the manuscript's Lorentz signs.

Run with Python 3.10 or later. These are independent transcriptions of the
formulas in st:fd185-1:components, st:cartan-wave:factor-three and jet:commute.
The program never parses TeX. The algebraic proof is in the manuscript.
"""
from itertools import combinations_with_replacement, product


INDEX = range(4)
SPATIAL = range(3)  # block indices 0,1,2 correspond to spatial slots 1,2,3
SIGN = (-1, 1, 1, 1)
PAIRS = ((0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (1, 2))
SLOTS = tuple(product(INDEX, repeat=4))


def table(electric, magnetic):
    """Expand the six-by-six table on 01, 02, 03, 23, 31, 12."""
    values = dict.fromkeys(SLOTS, 0)
    for i, (a, b) in enumerate(PAIRS):
        for j, (c, d) in enumerate(PAIRS):
            row, col = i % 3, j % 3
            if (i < 3) != (j < 3):
                value = magnetic[row, col]
            else:
                value = (1 if i < 3 else -1) * electric[row, col]
            values[a, b, c, d] = values[b, a, d, c] = value
            values[b, a, c, d] = values[a, b, d, c] = -value
    return values


def weyl_basis():
    zero = dict.fromkeys(product(SPATIAL, repeat=2), 0)
    # Two differences of diagonal units and three symmetric off-diagonals.
    blocks = [zero | {(i, i): 1, (2, 2): -1} for i in (0, 1)]
    blocks += [zero | {(i, j): 1, (j, i): 1}
               for i in SPATIAL for j in SPATIAL if i < j]
    return [table(m, zero) for m in blocks] + [table(zero, m) for m in blocks]


def check_weyl(u):
    for a, b, c, d in SLOTS:
        x = u[a, b, c, d]
        if x != -u[b, a, c, d] or x != -u[a, b, d, c] or x != u[c, d, a, b]:
            raise ValueError(f'Pair symmetry failed at {(a, b, c, d)}')
        if x + u[a, c, d, b] + u[a, d, b, c]:
            raise ValueError(f'Cyclic identity failed at {(a, b, c, d)}')
    for b, d in product(INDEX, repeat=2):
        if sum(SIGN[a] * u[a, b, a, d] for a in INDEX):
            raise ValueError(f'Trace failed at {(b, d)}')


def contractions(u, v):
    """Return P and -6 Pi B. The factor 6 clears both denominators."""
    b, m = {}, {}
    for a, j, c, d in SLOTS:
        b[a, j, c, d] = sum(SIGN[i] * SIGN[q] * u[i, q, a, j] * v[i, q, c, d]
                             for i, q in product(INDEX, repeat=2))
        m[a, j, c, d] = sum(SIGN[i] * SIGN[q] * u[i, a, c, q] * v[i, j, q, d]
                             for i, q in product(INDEX, repeat=2))
    p = {(a, j, c, d): -b[a, j, c, d] + 2 * (m[a, j, c, d] - m[a, j, d, c])
         for a, j, c, d in SLOTS}

    def projected(offset):
        twice = {(i, j): b[PAIRS[i] + PAIRS[j + offset]] + b[PAIRS[j + offset] + PAIRS[i]]
                 for i, j in product(SPATIAL, repeat=2)}
        trace = sum(twice[i, i] for i in SPATIAL)
        return {(i, j): -3 * value + (trace if i == j else 0)
                for (i, j), value in twice.items()}

    return p, table(projected(0), projected(3))


def traced_action(u, v, slots):
    """Act by u on all four slots of v, then take the traced cyclic difference."""
    def action(i, j, indices):
        return sum(SIGN[k] * u[i, j, x, k] * v[indices[:r] + (k,) + indices[r + 1:]]
                   for r, x in enumerate(indices) for k in INDEX)

    a, b, c, d = slots
    return sum(SIGN[i] * (action(i, a, (i, b, c, d)) - action(i, b, (i, a, c, d)))
               for i in INDEX)


def main():
    basis = weyl_basis()
    for u in basis:
        check_weyl(u)
    checks = 0
    for i, j in combinations_with_replacement(range(len(basis)), 2):
        u, v = basis[i], basis[j]
        p, projected = contractions(u, v)
        reverse, swapped = contractions(v, u)
        for slots in SLOTS:
            action = traced_action(u, v, slots) + traced_action(v, u, slots)
            if not action == p[slots] + reverse[slots] == projected[slots] == swapped[slots]:
                raise ValueError(f'Mismatch for basis pair {(i, j)} at slots {slots}')
            checks += 1
    print(f'{checks:,} component checks passed on {len(basis)} Weyl basis arrays.')


if __name__ == '__main__':
    main()
