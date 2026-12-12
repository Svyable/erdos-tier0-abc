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
