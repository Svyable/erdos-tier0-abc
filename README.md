# Erdős Tier 0 reductions as conditionals on single-ε abc (V1)

**This is a conditional package — an internal research output, not a submission.**
Every conditional theorem here rests on an unproved effective-abc hypothesis
(`AbcAt`, single fixed `ε₀`). Under the Svyable submission gate (full,
unconditional, end-to-end Lean proofs only), nothing in this repo is
submission-ready. It becomes submission-shaped only if the V1 hypothesis is
discharged (see "What would discharge V1" below).

## What is proved

**Outright (no abc hypothesis)** — `Tier0/Rad.lean`:
- `rad_sq_le_of_powerful`: for powerful `n`, `(rad n : ℝ)^2 ≤ n` — i.e.
  `rad n ≤ √n`. The shared key lemma (six consumers).
- `rad_pow_le_of_kfull`: the `k`-full generalisation.
- Radical API: multiplicativity on coprime pairs, monotonicity under
  divisibility, `rad (n!) = primorial n`, `rad (2^n * z) = 2 * rad z`
  (`z` odd), product of three consecutive powerful numbers is powerful.

**Conditional on `AbcAt (1/6)`** — `Tier0/Conditionals.lean`:
- Erdős #137 (k=3): finiteness of `n` with `n(n+1)(n+2)` powerful, `n ≤ K^12`.
- Erdős #364: finiteness of consecutive powerful triples, `n ≤ K^12`.
- Erdős #366(a)/(b)/(c): finiteness of consecutive 2-full/3-full pairs,
  `n ≤ K^36` / `K^36` / `K^12`.

**Conditional on `AbcAt (1/2)`**:
- Erdős #936, exponential family: finiteness of `n` with `2^n ± 1`
  powerful, `n ≤ 64·K^4`.
- Erdős #936, factorial family: finiteness of `n` with `n! ± 1` powerful,
  bounded by the `N` from the eventual primorial lemma.

**Conclusion type everywhere is FINITENESS, never nonexistence.**

## The exact V1 hypothesis

```lean
def AbcAt (ε₀ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε₀)
```

with `rad n = ∏ p ∈ n.primeFactors, p`. `K ≥ 0` is derived inside
(`abcAt_nonneg`, from `1 + 1 = 2`), not assumed. `AbcAt (1/6)` suffices
for #364, #366, #137; `AbcAt (1/2)` for #936.

## Certification evidence

Toolchain: Lean `v4.35.0-rc2`, Mathlib rev `0653561`. CI (`verify.yml`)
runs `lake build` plus a sorry/axiom audit on `Tier0.lean` (0 sorry,
standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
Local check logs for the certified files are in `checks/`
(`Rad.log`, `Abc.log`, `Conditionals2.log`).

## What would discharge V1

Alpöge's `AbcInequalityRationals` (V2, effective abc) implies V1 at every
`ε₀ = 1/(n+1)` — hence at `1/6` and `1/2` — so if that file lands, every
conditional here lands with it, with tower-sized explicit bounds. V1 does
not imply the full ∀ε family, and #850 nonexistence needs Baker V3, which
is not implied by V2 either.

## Follow-ups (tracked on the originating PR — no separate issues)

- Fixed-`k` factorial form (Cushing–Pascoe Thm 4.1 in full): stated as a
  `def` only; the `x = n!` case needs Bertrand's postulate + Legendre's
  formula — a separate work package.
- #137 (k=3) literature check: the argument is `[DERIVED]` (re-derived
  firsthand), not a literature citation — verify or correct.
- V1 discharge path: what makes this package submission-shaped.
