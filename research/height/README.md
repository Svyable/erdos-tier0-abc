# How costly is a short Fermat quotient determinant?

For the exact two thresholds with every prime available see [SPECTRUM.md](SPECTRUM.md).
For the all-degree Padé obstruction and the increasing sequence of hard minima see [PADE.md](PADE.md).

**Unconditional theorem.** A bound on the coefficients introduces a second
obstruction after one allows every prime of the triple. There is a
nonvacuous family on which even the weak target 0 < |W| < abc/6 requires
nearly linear coefficient height. The theorem concerns a specific
presentation of the determinants. It gives no proof or disproof of abc.

## The height window

Take a=1, b=c−1, c>1. Use the same two rows as in
[the parent](../wronskian/README.md). For p odd they are

    U_p = W_p(1,b) = (b−b^p)/p
    V_p = W_p(1,c) = (c−c^p)/p.

At p=2 multiply the first row by c and the second by b. This is the
parent's correction ensuring that abc divides p times the row. Let W
be a finite integer sum of pairs u_p U_p + v_p V_p. Combine repeated
indices and drop pairs with both coefficients zero. Let H be a positive
integer bounding every |u_p| and |v_p|. In the height window any prime
dividing bc can be used, and there is no limit on their number.

Define h(c) as the minimum such H producing 0 < 6|W| < bc, when one
exists. The Lean theorem **height_window** gives the upper witness and
the lower bound for every witness directly, without a minimum operator.

    For every η>0 there is a fixed n>0 such that for all sufficiently
    large k, at c=2^(4kn) we have

                      c^(1−η) < h(c) ≤ 2c.

The integer n is allowed to depend on η. Taking all primes of bc is
important here. Adding arbitrary larger primes outside bc is not covered
by this asymptotic statement.

**full_support** uses the smaller target motivated by abc. For every η>0
there is n>0 such that for every 0≤ε<1 and K>0, eventually for c=2^(kn)
and for any permitted choice of rows,

    0 < |W| ≤ K b rad(bc)^ε   implies   H > c^(1−η).

It makes no existence claim at the smaller threshold. The radical is the
product of distinct prime factors, written directly in Obstruction.lean.
Since c is a power of two, this radical is at most 2c. Thus the smaller
target eventually implies 6|W| < bc. This implication is kernel checked.

## The finite estimate

**height_or_index** works for arbitrary finite prime sets, even with
primes outside the triple. If 0 < 6|W| < bc, an active p≥5 satisfies

                            b < 16 p H.

Here is the argument. If all primes are at most 3 then bc divides 6W.
Otherwise let p≥5 be the largest active index and suppose b≥16pH.
With F(x)=(x^p−x)/p, the pair is the negative of

    (u_p+v_p) F(b) + v_p (F(b+1)−F(b)).

The discrete jump lies between b^(p−1)/2 and 2 b^(p−1), by the
elementary difference of adjacent powers. If u_p+v_p vanishes, the
jump remains with a nonzero integer coefficient. Otherwise the first
term has magnitude at least (2H+1)b^(p−1), enough to dominate the
second. In either case the pair has magnitude at least b^(p−1)/2.

Each lower odd prime has degree at most p−2. The corrected rows at
2 have degree 3, which also fits. All lower rows together contribute
at most 2pH(b+1)^(p−2) ≤ b^(p−1)/4. This rules out the short sum.

For the asymptotic result use the parent's exact order decomposition:
for a prime p dividing 2^(kn)−1, log p ≤ φ(n) k log 2 + 2^n.
Choose n with φ(n)<η n. Combining the two independent inequalities gives

    log H ≥ log c − φ(n) k log 2 − 2^n − log 16 > (1−η) log c

for large k. The only other prime of bc is 2.

## Where cancellation really works

For b=15t, t≥1, the following four coefficients give W=bc/15 exactly.

| p | u_p | v_p |
|---|---:|---:|
| 3 | 19t+2 | −28t |
| 5 | 1+6t | 1−6t |

Hence H=28t suffices. At t=1 the coefficients (21,−28,7,−5)
give W=16. Conversely, every representation below bc/6 using these
two primes needs H>b/80. These bounds prove linear order for fixed
support {3,5}. Since 15 divides 16^m−1, this explicit construction
also supplies the upper witness on the very same sequence as the
near-linear unrestricted-support lower bound.

## Scope and evidence

The input operator comes from [Buium's survey](https://arxiv.org/abs/1308.5194).
The coefficient height here measures a concrete pair of integer rows
per prime. It differs from the norm of a triple-additive derivation
in [Pasten](https://arxiv.org/abs/2106.16165) and
[Laniewski–Müller](https://arxiv.org/abs/2610.26490).
No priority claim is made. No proof route is inferred from
[Alpöge's statement archive](https://alpo.ge/statements_only.tar.gz).
At inspection its SHA-256 was
8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796.
It supplies no proof dependency.

The distinction between small output and small coefficients is essential.
The parent computes the ideal of possible outputs with arbitrary integers.
The new lower bound restricts how cheaply those outputs can be represented.
Changing generators, using very large auxiliary indices, or bounding the
output independently of the coefficients needs another argument.

## Reproduction

The Padé extension starts from eca3246e921930d9ceefdbc73fc8ee44d18def0e.
Use Lean 4.33.1 and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The replay builds
six pinned donor modules and the height modules.
With the pinned Mathlib build available, run from the repository root

    ABC_MATHLIB=/absolute/path/to/mathlib bash research/height/replay.sh

The replay now checks 122 named declarations including the donor modules,
warnings fatal, with standard axioms only. The temporary Layers copy adds
one axiom print command for the parent helper pow_gt. It runs exact Python
arithmetic both normally and with assertions disabled. The experiments
include a constructive upper bound, the strict threshold, mixed signs
and all lower-row contributions taken with adverse signs. The isolated
replay is separate from the root Lake package.

## Exact threshold and a general separation test

The later module [Exact.lean](Exact.lean) optimizes all six integral
coefficients simultaneously. For b=15t and t a positive integer, allow
only the two corrected rows at 2 and both rows at each of 3 and 5.
The least coefficient height giving 0 < 6|W| < b(b+1) is exactly

    ceil((29t+2)/7).

This is Three.threshold, stated as an equivalence for every integer
budget H. Three.upper attains W=2b(b+1)/15 with that budget.
The lower bound decodes -30W/(b(b+1)) into an integer. Two successive
bounds on the leading term force the coefficients at 5 up to simultaneous
sign. A congruence then excludes the last two possible smaller budgets.
This theorem optimizes the indicated three primes only. The [full-support
extension](SPECTRUM.md) removes the restriction under a cubic bound
on the prime factors and gives the next threshold as well.

[Separation.lean](Separation.lean) proves the integer determinant
inequality pair_separation for any active odd pair. Put d=b^p, n=(b+1)^p.
For two integer pairs (q,r),(s,t) with qt-rs nonzero, one of them, say
(q,r), satisfies

    d ≤ |q| |du+nv| + |v| |dr-nq|.

The theorem identifies du+nv with the original determinant pair after
clearing p and restoring the linear terms. It takes the two pairs as
inputs. The [Padé extension](PADE.md) constructs such pairs and proves
their bounds in Lean. The Python checks test the witnesses for t=1 through
10000 and exhaustively
exclude every smaller budget for t=1 through 6 by splitting the six
coefficients into two groups of three.
