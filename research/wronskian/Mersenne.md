# A power saving for Pasten derivatives is equivalent to a radical bound on the Mersenne family

Set c=2^m and b=c−1. Use integer weights ψ and write

    dψ(n) = Σ_{p|n} (n/p) v_p(n) ψ(p).

The weights may vary with m. A derivative has the required properties
when dψ(b)=dψ(c)≠0. These are exactly additivity and a nonzero Wronskian
at 1+b=c because dψ(1)=0. Put H=max |ψ(p)| over the primes of bc.
All other coordinates can be set to zero.

## Exact theorem

[all_exponents_iff](PowerCriterion.lean) proves that the following
two assertions are equivalent.

1. There is a δ>0 such that rad(2^m−1) ≥ (2^m)^δ for every sufficiently
   large m.
2. There is an η>0 such that for every sufficiently large m with 2^m−1
   composite there is a derivative as above with H ≤ (2^m)^(1−η).

The equivalence is unconditional. Neither existence assertion is proved.
All analytic steps in the equivalence are checked in Lean. The exponent
loss is explicit. For each δ>0, for all sufficiently large m with b
composite, mersenne_transfer proves both implications on the same triple.

* rad(b) ≥ c^δ implies a derivative with H ≤ c^(1−δ/12).
* A derivative with H ≤ c^(1−δ) implies rad(b) ≥ c^(δ/2).

The threshold depends only on δ. The lemma mersenne_iff allows an
arbitrary restriction on m, with composite b on both sides.
If b is prime, dψ(b)=ψ(b) gives H ≥ m c/2, while rad(b)=b.
This explains the exception on the derivative side.

[Pasten, Theorem 4.5 and Corollary 4.6](https://arxiv.org/abs/2106.16165)
relate the general conjectures. The forward theorem there assumes an
abc exponent M strictly between 1 and 2 for all primitive triples.
Here any fixed positive radical exponent on this particular family
suffices. The construction below is elementary. No priority claim.

## The finite construction

Put D=∏_{p|b, p∤v_p(b)} p and T=m c/2.
The constant weight 1 realizes denominator D in d₁(b)/b.
The denominator identity gives D gcd(b,d₁(b))=b. Let g=b/D.

For a positive integer Z with m≤Z, Z²≤D and Z³≤b, the lemma
[saving_two_factors](RadicalSaving.lean) constructs a derivative with

    H Z ≤ 3m² b

whenever b has at least two distinct prime factors. Every composite
Mersenne number does. Indeed if b=p^e for odd prime p, p² is 1 modulo
2(p+1). An even e contradicts 4|c. An odd e gives c congruent to
p+1 modulo 2(p+1), hence p+1 divides c. Since c is a power of two,
p+1 cannot be a proper divisor of c with this congruence. Thus b=p.

**Residue construction.** Suppose qZ≤b for every prime q dividing b.
Choose p|b with pZ≤D. If some prime is absent from D, it divides
its multiplicity, which is less than m, so it works. Otherwise two
distinct primes have product at most D and the smaller works.

[bounded_residues](RadicalLift.lean) chooses one integer L by Bézout so
L d₁(b) is congruent to Tg modulo b. Set y(q)=L mod q at each q|b.
Every term changes by a multiple of b, so d_y(b)+bk=Tg for an
integer k. Each multiplicity and the number of distinct primes are
less than m. Thus |d_y(b)|≤bm² and |k|≤mg+m². With e=v_p(b) set

    ψ(2)=eg,   ψ(q)=e y(q)+[q=p] p k     for q|b.

The extra term contributes ebk. Therefore dψ(b)=eTg=dψ(c)>0.
For the height estimate use qZ≤b, pZg≤Dg=b and e<m. This construction
allows negative k and repeated factors.

**Large prime construction.** If pZ>b, put t=b/p<Z. Then p>t by Z³≤b,
so v_p(b)=1. For any other prime q|b we have q|t. Put e=v_q(b) and set

    ψ(2)=2te,   ψ(p)=em,   ψ(q)=mtq.

The common value is temc and HZ≤2m²Z³≤2m²b. Both constructions vanish
away from the primes indicated.

## Closing the analytic estimates

Every individual denominator divides D. Thus for nonzero Wronskian
b≤DmH by coordinate_lower. Conversely for each fixed integer K≥1,

    K log rad(b) ≤ K log D + log b + K Σ_{1≤j<K} log j.

Indeed each missing prime p≥K divides v_p(b), so it appears at least
K times. Choose K>4/δ and absorb the fixed sum at large m. This yields
D≥c^(δ/2) whenever rad(b)≥c^δ. Taking Z=floor(D^(1/3)) gives m≤Z
eventually. The construction and absorption of 3m² then give the
claimed δ/12 saving. The converse follows by absorbing m and using
b≥c/2. See inactive_loss, den_of_radical, power_of_den and den_of_power.

## Independent checks

The [replay](README.md#sources-and-replay) includes exact integer tests
of both constructions for 41 exponents up to 50. It certifies by finite
enumeration that the minimum H is 33, 117 and 1898 at m=9,11,23
respectively. For m=23 the weights at 2,47,178481 are 3,1622,−1898.
The enumeration is in Python. None of these numerical checks is used
as a premise in Lean.
