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


def test_saving():
    from fractions import Fraction
    from math import isqrt
    def cube_root(b):
        lo, hi = 0, b+1
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**3 <= b:
                lo = mid
            else:
                hi = mid
        return lo

    counts = [0, 0]
    for m in range(3, 51):
        b, t = 2**m-1, m*2**(m-1)
        ps = list(primes(b))
        e = {p: valuation(b, p) for p in ps}
        act = [p for p in ps if e[p] % p]
        if len(act) < 2:
            continue
        d = prod(act)
        z = min(cube_root(b), isqrt(d))
        weights = {}
        if ps[-1]*z > b:
            counts[1] += 1
            p, q = ps[-1], ps[0]
            s = b//p
            weights = {2: 2*s*e[q], p: e[q]*m, q: m*s*q}
        else:
            counts[0] += 1
            a = act[0]
            x = sum((b//p)*e[p] for p in ps)
            g = gcd(x, b)
            require(g*d == b, (m, x, g, d))
            common = t*pow(x//g, -1, d)
            y = {p: common % p for p in ps}
            value = coordinates(b, y)[0]
            k, rem = divmod(t*g-value, b)
            require(rem == 0 and abs(k) <= m*g+m*m, (m, k))
            weights = {p: e[a]*y[p] for p in ps}
            weights[2] = e[a]*g
            weights[a] += a*k
        w = coordinates(b, weights)[0]
        h = max(map(abs, weights.values()))
        require(w == t*weights[2] != 0 and h*z <= 3*m*m*b, (m, z, weights))
        require(b <= m*h*d, (m, h, d))
        rs = list(primes(m))
        if m%2 and len(rs) == 1:
            r = rs[0]
            used = [p for p in ps if weights[p]]
            require(all((p-1) % (2*r) == 0 for p in ps), (r, ps))
            weighted = sum(Fraction(2*r*abs(weights[p]), p) for p in used)
            harmonic = sum(Fraction(1, j+1) for j in range(len(used)))
            require(m*r < weighted <= h*harmonic, (m, weights))
    require(all(counts), counts)
    print('PASS', counts[0], 'residue lifts and', counts[1], 'large prime lifts')

    # For two primes p<q dividing b=pq, solve q*x+p*y=t*u directly.
    # A strictly smaller height would force 1 <= u <= (p+q)*(H-1)//t
    # after a simultaneous sign change. This also bounds the entire search.
    for m, p, q, u, x, y in [(9, 7, 73, 1, 33, -15), (11, 23, 89, 1, 117, 37),
                              (23, 47, 178481, 3, 1622, -1898)]:
        t, h = m*2**(m-1), max(u, abs(x), abs(y))
        require(list(primes(2**m-1)) == [p, q] and p*q == 2**m-1, m)
        require(q*x+p*y == t*u != 0, m)
        for v in range(1, min(h-1, (p+q)*(h-1)//t)+1):
            for a in range(1-h, h):
                rest = t*v-q*a
                require(rest % p or abs(rest//p) >= h, (m, v, a))
        print('PASS exact minimum height', h, 'at exponent', m)


if __name__ == "__main__":
    test_saving()
