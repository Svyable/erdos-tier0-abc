# The two exact jumps below one sixth of the product

The Lean entry point is [exact_scales](TwoScales.lean). The finite
results work for each integer c satisfying the assumptions below,
independently of the construction of the increasing sequence.

## Statement

Use the two [Fermat quotient rows](README.md) at each prime dividing
T = b(b+1), with b = c−1. The rows at 2 have the stated correction.
Let H bound the absolute value of each integer coefficient, and let W
be the resulting sum. Assume b = 15t with t a positive integer and

    (8p)³ < b for every prime p ≥ 7 dividing T.

No restriction on gaps between these primes is needed.

For every integer H, the following are equivalences. Each event requires
at least one representation within budget.

| Event | Necessary and sufficient condition | Lean |
| --- | --- | --- |
| 0 < 6\|W\| < T | 7H ≥ 29t+2 | [exact_hit](Spectrum.lean) |
| 0 < 15\|W\| < 2T | 7H ≥ 34t+1+5·[H even] | [exact_deep](SecondThreshold.lean) |

Here [H even] equals one for even H and zero otherwise. The first
minimum is ceil((29t+2)/7). The second is the least integer meeting
the second condition. Starting at ceil((34t+1)/7), at most one
increment is necessary. The two jumps can coincide for small inputs.

More precisely, [spectrum](Spectrum.lean) handles every signed W in
the punctured interval 0 < 6|W| < T for every 0 ≤ H ≤ 5t.
Only the magnitudes 2T/15 and T/30 occur. The first is available
exactly under the first budget condition and the second exactly under
the second. Both signs occur whenever the magnitude is available.
There is no claim of such a two-point classification above 5t.

## Why every prime is accounted for

For the largest active prime p ≥ 7, set q = 2b+1−p and r = 2b+1+p.
With (u,v) its coefficients, the integer qu+rv is even. If it vanished,
multiplication by 2b+1 and the identity (2b+1)² = 4T+1 would give
p dividing u+v. Writing u+v = pℓ gives qℓ = −2v. Since 3|v| ≤ b
and q > 2b/3, this forces ℓ = v = u = 0, violating activity.
The factor of two in the resulting lower bound is important.

[FirstOrder.lean](FirstOrder.lean) combines this with the degree-one
Padé error to show

    |b^p u + (b+1)^p v| > (24/25) b^(p−1).

[Neighbor.lean](Neighbor.lean) keeps the denominator p−2 in the
possible neighboring pair. After multiplication by p, that pair
contributes at most (19/20) b^(p−1). Every remaining lower index
contributes in aggregate at most 4p² b^(p−2) after the same scaling.
The difference 24/25 − 19/20 = 1/100 absorbs the latter sum, the
linear corrections, and pT. Thus |W| > T. The proof uses divisibility
at the largest index only. [SharpSupport.lean](SharpSupport.lean)
reduces every representation of magnitude at most T in this budget
to a six-coefficient box, including zero pairs, and proves the reverse
construction with all inactive pairs removed.

## Why parity matters

The integer code −30W/T from [Exact.lean](Exact.lean) has absolute
value from one to four in the short interval. Its leading carry forces
the pair at 5 up to a common sign throughout H ≤ 5t. In the orientation
with u+v = −1 and v = 3t, the code is 6+5r. Hence it equals −4 or 1.
For code 1, [Bands.lean](Bands.lean) derives

    2y+k = −2t−1
    2x+3j+2k = −34t−1.

Here (j,k) is the pair at 2 and (x,y) the pair at 3. Both j and k are
odd. For even H each must be at least −H+1. Their weights in the second
equation are three and two, accounting for all five units. Choosing
j = k = −H + [H even] and solving for x,y attains the bound. The
opposite orientation gives positive T/30. For H > 5t one may reuse the
witness at 5t. The only positive t where that budget could fail are
2 and 4, excluded by the prime factors 31 and 61 respectively.

At c = 154982971 the parity-free condition predicts H = 50184962.
[ParityWitness.lean](ParityWitness.lean) certifies failure there and
success at 50184963 with unrestricted support. The primes 11 and 13
are both available. An independent search in [check.py](check.py)
finds this to be the first such c under the finite assumptions. This
minimality is computational. The search generates all possible c
through that bound by ordered prime factors below 68, since (8·68)³
already exceeds the bound. It checks both c and c−1. A separate
split enumeration checks all six-coefficient boxes through t = 6.

## Same endpoint and scope

The proof of [superpolynomial_sharp](Superpoly.lean) retains the above
prime bounds from the construction on branch research/pade-height
at 08b50a30ebfbc743ee6cc912afb2bfe68b39c711. On one strictly increasing
sequence C, both exact thresholds and the spectrum hold at each C(j).
At that same endpoint the least positive representable value T/rad(T)
is attained, and every representation of it has height greater than
C(j)^j. The sequence uses classical choice. No identification with a
specified primorial sequence is needed or asserted.

All implications in the stated theorems, including the analytic
construction of the sequence, are in Lean. The result concerns this
presentation of the Fermat quotient rows. It leaves abc open.
See [the replay instructions](README.md#reproduction).
