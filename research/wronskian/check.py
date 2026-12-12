"""Independent regressions with direct integer Fermat quotients and exact gcds."""
from itertools import combinations
from math import gcd, prod


def require(test, data):
    if not test:
        raise ValueError(data)


def primes(n):
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def wr(p, x, y):
    def delta(t):
        v, r = divmod(t - t**p, p)
        require(r == 0, (p, t))
        return v
    return x * delta(y) - y * delta(x)


def pair(p, a, b):
    c = a+b
    return (wr(p, a, b) * (c if p == 2 else 1),
            wr(p, a, c) * (b if p == 2 else 1))


def test():
    tests = triples = 0
    for c in range(2, 61):
        for a in range(1, c):
            b = c-a
            if gcd(a, b) != 1:
                continue
            triples += 1
            t = a*b*c
            ps = sorted(set(primes(t)) | {2, 3, 7, 13})
            rows = {p: pair(p, a, b) for p in ps}
            for size in range(1, len(ps)+1):
                for chosen in combinations(ps, size):
                    if 3 not in chosen and 2 not in chosen:
                        continue
                    got = gcd(*(w for p in chosen for w in rows[p]))
                    want = t // prod(p for p in chosen if t % p == 0)
                    require(got == want, (a, b, chosen, got, want))
                    tests += 1
    # Losing the 2 correction can lose a repeated odd factor.
    require(wr(2, 1, 8) % 12 != 0 and pair(2, 1, 8)[0] % 12 == 0, "2 correction")
    # Without 2 or 3, even if it does not divide T, equality may fail.
    require(gcd(*pair(5, 1, 4)) != 20//5, "3 omitted")
    require(gcd(*pair(3, 1, 4), *pair(5, 1, 4)) == 4, "3 restored")
    # Test the strongest two-prime budget against the squared ceiling.
    c = 2**20
    t = c*(c-1)
    ps = list(primes(t))
    r = prod(ps)
    best = max(prod(s) for s in combinations(ps, 2))
    require((r, best) == (419430, 1271) and best**2 * r < c**2, "adaptive witness")
    print("PASS", triples, "primitive triples and", tests, "prime selections")
    print("Two-prime obstruction", best**2 * r, "<", c**2)


if __name__ == "__main__":
    test()


def valuation(n, p):
    e = 0
    while n and n % p == 0:
        n //= p
        e += 1
    return e


def coordinates(n, weights):
    from fractions import Fraction
    terms = [(p, valuation(n, p) * weights.get(p, 0)) for p in primes(n)]
    ratio = sum((Fraction(t, p) for p, t in terms), Fraction())
    active = prod(p for p, t in terms if t % p)
    require(active == ratio.denominator, (n, weights, ratio))
    return int(ratio * n), active


def pasten():
    from itertools import product
    total = additive = nonzero = 0
    for c in range(2, 26):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1:
                continue
            t = a*b*c
            ps = list(primes(t))
            for values in product(range(-2, 3), repeat=len(ps)):
                weights = dict(zip(ps, values))
                (x, u), (y, v), (z, w) = [coordinates(i, weights) for i in (a, b, c)]
                total += 1
                if x+y != z:
                    continue
                additive += 1
                wronskian = a*y-b*x
                nonzero += int(wronskian != 0)
                require(u*v*w*gcd(t, wronskian) == t, (a, b, weights))
                if a == 1 and len(list(primes(c))) == 1:
                    q = next(primes(c))
                    require(v*gcd(b, valuation(c, q)*weights[q]) == b, (b, c, weights))
    # Check the two-coordinate witnesses without factoring large Mersenne numbers.
    for m in range(2, 514, 2):
        c = 2**m
        b = c-1
        e = valuation(b, 3)
        x, y = b*e, 3*(c//2)*m
        require(b % 3 == 0 and (b//3)*e*y == (c//2)*m*x != 0, m)
        require(max(x, y) <= 3*m*c and (e*y) % 3 == 0, m)
        require((b//3)*e*(y+1) != (c//2)*m*x, m)
    # Primitive and additive hypotheses matter for the three-factor identity.
    def identity(a, b, weights):
        c = a+b
        (x, u), (y, v), (z, w) = [coordinates(i, weights) for i in (a, b, c)]
        return (x+y == z, u*v*w*gcd(a*b*c, a*y-b*x) == a*b*c)
    require(identity(1, 1, {2: 1}) == (False, False), "additivity removed")
    require(identity(3, 3, {3: 1}) == (True, False), "coprimality removed")
    require(coordinates(4, {2: 1}) == (4, 1), "inactive valuation")
    require(coordinates(6, {2: 2, 3: -3}) == (0, 1), "inactive cancellation")
    print("PASS", total, "coordinate assignments,", additive, "additive,", nonzero,
          "nondegenerate, 256 two-coordinate witnesses")


if __name__ == "__main__":
    pasten()
