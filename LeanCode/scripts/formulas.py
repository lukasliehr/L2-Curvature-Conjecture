#!/usr/bin/env python3
"""Test the coordinate formulas of Showcase.lean outside Lean on known geometries.

Functions are Taylor polynomials around a point, with rational coefficients except for Kerr. The
class Metric repeats the definitions of LocalMetric in Showcase.lean. The tests compare them with
the round sphere, Schwarzschild, Kasner and Kerr, check the Bianchi and Ricci identities and the
equations of Gauss and Codazzi on random metrics, and compare lengths in two charts.
"""
import math
import random
from fractions import Fraction as Q
from itertools import product


class Jet:
    """A polynomial in n displacements, truncated above the degree k."""

    def __init__(self, n, k, c):
        self.n, self.k, self.c = n, k, c

    def like(self, a):
        return a if isinstance(a, Jet) else Jet(self.n, self.k, {(0,) * self.n: a} if a else {})

    def __add__(self, other):
        other = self.like(other)
        k = min(self.k, other.k)
        c = {e: a for e, a in self.c.items() if sum(e) <= k}
        for e, a in other.c.items():
            if sum(e) <= k:
                c[e] = c.get(e, 0) + a
        return Jet(self.n, k, c)

    __radd__ = __add__

    def __neg__(self):
        return Jet(self.n, self.k, {e: -a for e, a in self.c.items()})

    def __sub__(self, other):
        return self + -self.like(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.like(other)
        k, c = min(self.k, other.k), {}
        for e, a in self.c.items():
            for f, b in other.c.items():
                if a and b and sum(e) + sum(f) <= k:
                    h = tuple(map(int.__add__, e, f))
                    c[h] = c.get(h, 0) + a * b
        return Jet(self.n, k, c)

    __rmul__ = __mul__

    def at(self):
        return self.c.get((0,) * self.n, 0)

    def series(self, f):
        """The composition with a function that has the Taylor coefficients f at the value."""
        x, r = self - self.at(), self.like(f[self.k])
        for a in reversed(f[:self.k]):
            r = r * x + a
        return r

    def power(self, e, root):
        """The real power of exponent e, whose value at the point is root."""
        c = [root]
        for i in range(1, self.k + 1):
            c.append(c[-1] * (e - i + 1) / i / self.at())
        return self.series(c)

    def inv(self):
        return self.power(-1, 1 / self.at())

    def diff(self, v):
        c = {}
        for e, a in self.c.items():
            if e[v]:
                c[e[:v] + (e[v] - 1,) + e[v + 1:]] = a * e[v]
        return Jet(self.n, self.k - 1, c)


def var(n, k, i, a):
    return Jet(n, k, {tuple(int(j == i) for j in range(n)): 1 + 0 * a, (0,) * n: a})


def inverse(m):
    n, one = len(m), 1 + 0 * m[0][0]
    a = [list(r) + [one if i == j else 0 * one for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        p = a[i][i].inv() if isinstance(a[i][i], Jet) else 1 / a[i][i]
        a[i] = [p * x for x in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return [r[n:] for r in a]


class Metric:
    """The definitions of LocalMetric. The first coordinate direction has the number `first`."""

    def __init__(self, g, first=0):
        self.g, self.first, self.I, self.h = g, first, range(len(g)), inverse(g)
        half = (1 + 0 * g[0][0].at()) / 2
        dg = [[[self.d(l, x) for l in self.I] for x in r] for r in g]
        self.G = [[[half * sum(self.h[m][l] * (dg[j][l][i] + dg[i][l][j] - dg[i][j][l])
                   for l in self.I) for j in self.I] for i in self.I] for m in self.I]
        self.R = {(m, l, i, j): self.d(i, self.G[m][j][l]) - self.d(j, self.G[m][i][l])
                  + sum(self.G[m][i][a] * self.G[a][j][l] - self.G[m][j][a] * self.G[a][i][l]
                        for a in self.I) for m, l, i, j in product(self.I, repeat=4)}

    def d(self, i, f):
        return f.diff(i + self.first)

    def riem(self):
        return {(k, l, i, j): sum(self.g[k][m] * self.R[m, l, i, j] for m in self.I)
                for k, l, i, j in self.R}

    def ric(self):
        return {(l, j): sum(self.R[i, l, i, j] for i in self.I)
                for l, j in product(self.I, repeat=2)}

    def nabla(self, t):
        r = len(next(iter(t)))
        return {a: self.d(a[0], t[a[1:]]) - sum(
            self.G[m][a[0]][a[s + 1]] * t[a[1:s + 1] + (m,) + a[s + 2:]]
            for s in range(r) for m in self.I) for a in product(self.I, repeat=r + 1)}

    def tr(self, t):
        r = len(next(iter(t))) - 2
        return {a: sum(self.h[i][j] * t[(i, j) + a] for i in self.I for j in self.I)
                for a in product(self.I, repeat=r)}


def at(t):
    return {a: x.at() for a, x in t.items()}


def matrix(g):
    return [[x.at() for x in r] for r in g]


def norm_sq(h, t):
    """The sum of h^{a1 b1} ... h^{ar br} T_a T_b, contracted slot by slot."""
    h, u = inverse(h), t
    for s in range(len(next(iter(t)))):
        u = {a: sum(h[a[s]][b] * u[a[:s] + (b,) + a[s + 1:]] for b in range(len(h))) for a in t}
    return sum(u[a] * t[a] for a in t)


def slab(n, g):
    """The spacetime metric -n^2 dt^2 + g and the positive definite n^2 dt^2 + g at the point."""
    full = [[-(n * n) if i == j == 0 else g[i - 1][j - 1] if i and j else n.like(0)
             for j in range(4)] for i in range(4)]
    plus = matrix(full)
    plus[0][0] = n.at() ** 2
    return Metric(full), plus


failures = 0


def test(name, holds):
    global failures
    failures += not holds
    print("ok  " if holds else "FAIL", name)


def close(x, y=0.0):
    return abs(x - y) < 1e-9 * max(1, abs(y))


def diagonal(f):
    return [[x if i == j else x.like(0) for j in range(len(f))] for i, x in enumerate(f)]


def sphere():
    a = Q(3, 2)
    y = [var(3, 3, i, q) for i, q in enumerate((Q(1, 3), Q(-2, 5), Q(1, 2)))]
    f = a * a + sum(x * x for x in y)
    p = Metric(diagonal([4 * a ** 4 * (f * f).inv()] * 3))
    ric = p.ric()
    test("sphere of radius a: Ric = 2 g / a^2",
         all(x.at() == 2 / a ** 2 * p.g[i][j].at() for (i, j), x in ric.items()))
    test("sphere: scalar curvature 6 / a^2 and |Ric|^2 = 12 / a^4",
         p.tr(ric)[()].at() == 6 / a ** 2 and norm_sq(matrix(p.g), at(ric)) == 12 / a ** 4)
    test("sphere: the covariant derivative of Ric vanishes", not any(at(p.nabla(ric)).values()))


def schwarzschild():
    m = Q(1, 2)
    y = [var(4, 3, i, q) for i, q in enumerate((Q(0), Q(1), Q(2), Q(2)))]
    s = (y[1] * y[1] + y[2] * y[2] + y[3] * y[3]).power(Q(-1, 2), Q(1, 3)) * (m / 2)
    n, f = (1 - s) * (1 + s).inv(), (1 + s) * (1 + s)
    p, h = slab(n, diagonal([f * f] * 3))
    radius = 3 * (1 + m / 6) ** 2
    test("Schwarzschild: Ric = 0", not any(at(p.ric()).values()))
    test("Schwarzschild: |R|^2 = 48 m^2 / r^6",
         norm_sq(h, at(p.riem())) == 48 * m ** 2 / radius ** 6)


def kasner():
    t = var(4, 2, 0, Q(8))
    g = diagonal([t.power(2 * e, Q(2) ** int(6 * e)) for e in (Q(2, 3), Q(2, 3), Q(-1, 3))])
    test("Kasner: Ric = 0", not any(at(slab(t.like(Q(1)), g)[0].ric()).values()))


def kerr(m, a, r0, z0):
    r, z = var(3, 3, 0, r0), var(3, 3, 1, z0)
    s, c = math.sin(z0), math.cos(z0)
    sin = z.series([(s, c, -s, -c)[i % 4] / math.factorial(i) for i in range(4)])
    cos = z.series([(c, -s, -c, s)[i % 4] / math.factorial(i) for i in range(4)])
    sigma, delta = r * r + a * a * cos * cos, r * r - 2 * m * r + a * a
    big = (r * r + a * a) * (r * r + a * a) - a * a * delta * sin * sin
    p = Metric(diagonal([sigma * delta.inv(), sigma, big * sin * sin * sigma.inv()]))
    q = delta * sigma * big.inv()
    shift = -2 * m * a * r * big.inv() * p.g[2][2]
    b = p.nabla({(0,): r.like(0.0), (1,): r.like(0.0), (2,): shift})
    k = {(i, j): (b[i, j] + b[j, i]) * q.power(-0.5, q.at() ** -0.5) * 0.5 for i, j in b}
    h, size = matrix(p.g), norm_sq(matrix(p.g), at(k))
    test(f"Kerr slice, a = {a}: tr k = 0, div k = 0 and scalar curvature |k|^2 = {size:.6f}",
         size > 1e-6 and close(p.tr(k)[()].at()) and close(p.tr(p.ric())[()].at(), size)
         and close(norm_sq(h, at(p.tr(p.nabla(k))))))


def number(d):
    return Q(random.randint(-d, d), random.randint(d + 1, 2 * d))


def jet(n, k, value, degree):
    return Jet(n, k, {e: number(5) if sum(e) else Q(value)
                      for e in product(range(degree + 1), repeat=n) if sum(e) <= degree})


def symmetric(n, k, values, degree):
    g = [[jet(n, k, values[i] if i == j else number(5) / 4, degree) for j in range(3)]
         for i in range(3)]
    return [[g[min(i, j)][max(i, j)] for j in range(3)] for i in range(3)]


def identities():
    p, i3 = Metric(symmetric(3, 3, (2, 3, 4), 3)), range(3)
    r, ric = p.riem(), p.ric()
    v, d = at(r), at(p.nabla(r))
    test("random metric: the covariant derivative of g vanishes",
         not any(at(p.nabla({(i, j): p.g[i][j] for i in i3 for j in i3})).values()))
    test("random metric: symmetries of R and the first Bianchi identity",
         all(v[k, l, i, j] == -v[l, k, i, j] == -v[k, l, j, i] == v[i, j, k, l]
             and v[k, l, i, j] + v[k, i, j, l] + v[k, j, l, i] == 0 for k, l, i, j in v))
    test("random metric: the second Bianchi identity",
         all(d[m, k, l, i, j] + d[i, k, l, j, m] + d[j, k, l, m, i] == 0 for m, k, l, i, j in d))
    w = p.tr(p.nabla(ric))
    test("random metric: div Ric is half the gradient of the scalar curvature",
         all(2 * w[j,].at() == p.d(j, p.tr(ric)[()]).at() for j in i3))
    f = {(i,): jet(3, 3, number(5), 3) for i in i3}
    e = at(p.nabla(p.nabla(f)))
    test("random metric: the Ricci identity for covectors", all(
        e[a, b, c] - e[b, a, c] == -sum((p.R[m, c, a, b] * f[m,]).at() for m in i3)
        for a, b, c in e))


def slicing():
    g, n, i3 = symmetric(4, 3, (2, 3, 4), 3), jet(4, 3, Q(3, 2), 3), range(3)
    p, s = slab(n, g)[0], Metric(g, 1)
    r, h = at(p.ric()), inverse(matrix(p.g))
    k = {(i, j): -(g[i][j].diff(0) * n.inv()) * Q(1, 2) for i in i3 for j in i3}
    trace, div = s.tr(k)[()], s.tr(s.nabla(k))
    scalar = sum(h[a][b] * r[a, b] for a, b in r)
    test("random slicing, dg/dt = -2 n k: the equation of Gauss",
         2 * r[0, 0] / n.at() ** 2 + scalar == s.tr(s.ric())[()].at()
         - norm_sq(matrix(g), at(k)) + trace.at() ** 2)
    test("random slicing: the equation of Codazzi",
         all(r[0, i + 1] / n.at() == s.d(i, trace).at() - div[i,].at() for i in i3)
         or all(r[0, i + 1] / n.at() == div[i,].at() - s.d(i, trace).at() for i in i3))


def compose(f, x):
    k = min(y.k for y in x)
    r = x[0].like(Q(0))
    for e, a in f.c.items():
        if sum(e) <= k:
            t = x[0].like(a)
            for y, m in zip(x, e):
                for _ in range(m):
                    t = t * y
            r = r + t
    return r


def pull(b, x, first):
    """The components of a bilinear form in the new coordinates x."""
    n, y = range(3), x[first:]
    j = [[y[a].diff(i + first) for i in n] for a in n]
    c = [[compose(b[a][e], x) for e in n] for a in n]
    return [[sum(j[a][i] * j[e][l] * c[a][e] for a in n for e in n) for l in n] for i in n]


def change(n, k, first):
    a = ((Q(1), Q(1, 3), Q(0)), (Q(-1, 2), Q(3, 2), Q(1, 4)), (Q(1, 5), Q(0), Q(2, 3)))
    x = [Jet(n, k, {e: number(3) for e in product(range(3), repeat=n)
                    if sum(e) == 2 and not sum(e[:first])}) for _ in range(3)]
    x = [x[i] + sum(a[i][j] * var(n, k, j + first, Q(0)) for j in range(3)) for i in range(3)]
    return [var(n, k, 0, Q(0))] * first + x


def charts():
    g, k, x = symmetric(3, 3, (2, 3, 4), 2), symmetric(3, 3, (1, -2, 1), 2), change(3, 4, 0)

    def lengths(g, k):
        p, h = Metric(g), matrix(g)
        t = {(i, j): k[i][j] for i in range(3) for j in range(3)}
        s, r = p.nabla(t), p.ric()
        return [p.tr(t)[()].at(), p.tr(r)[()].at(),
                *(norm_sq(h, at(u)) for u in (t, s, p.nabla(s), p.tr(s), r, p.nabla(r)))]
    a = lengths(g, k)
    test("two charts: tr k, div k, the scalar curvature and the lengths of k, Ric and derivatives",
         all(a) and a == lengths(pull(g, x, 0), pull(k, x, 0)))
    g, n, x = symmetric(4, 3, (2, 3, 4), 2), jet(4, 3, Q(5, 4), 2), change(4, 4, 1)

    def curvature(n, g):
        p, h = slab(n, g)
        r = p.riem()
        return [norm_sq(h, at(r)), norm_sq(h, at(p.nabla(r)))]
    a = curvature(n, g)
    test("two charts of S: the lengths of the spacetime curvature and of its derivative",
         all(a) and a == curvature(compose(n, x), pull(g, x, 1)))


if __name__ == "__main__":
    random.seed(1)
    sphere()
    schwarzschild()
    kasner()
    kerr(1.0, 0.6, 3.1, 1.1)
    kerr(1.0, 0.95, 2.3, 0.7)
    identities()
    slicing()
    charts()
    raise SystemExit(f"{failures} tests failed" if failures else 0)
