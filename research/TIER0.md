# Tier 0 Erdős reductions as conditionals (DZ-3)

**Status of this document:** DZ-3 working record. The Lean files in `Tier0/` are the
authority on what is proved; this file maps each Erdős problem to its conditional
status and states exactly what the conditionals rest on. Nothing here is a
submission: every conditional theorem is an INTERNAL research output (PR #15 gate:
full unconditional only for submission). Conclusion type everywhere below is
FINITENESS, never nonexistence.

**Sources:** Definition Zero tracks T4 (`tracks/T4-ERDOS-GRAPH.md`, §§0, 3–5, 7) and
T3 (`tracks/T3-WEAKEST-LEMMAS.md`). Evidence grades follow T4: `[LIT]` = published
theorem read firsthand or via the erdosproblems.com page text; `[DERIVED]` = argument
re-derived firsthand from the stated abc hypothesis; `[FORUM]` = erdosproblems.com
discussion comment (site says comments are not verified).

**Workspace:** `~/workspace/alpoge-statements/definition-zero/attacks/tier0/`
- `Tier0/Rad.lean` — `rad`, `KFull`, `Powerful`, L-rad-pow / L-rad-kfull and helpers.
- `Tier0/Abc.lean` — the V1 hypothesis, power forms, tail bound, factorial input.
- `Tier0/Conditionals.lean` — the Tier 0 conditional theorems.
- `checks/` — Lean check logs (`Rad.log`, `Abc.log`, `Conditionals.log`).

---

## 0. The exact V1 statement the conditionals rest on

Single-ε abc (T4 §0, variant V1) at one fixed `ε₀`, over ℚ (integers):

```lean
/-- Single-ε abc (variant V1, T4 §0) at `ε₀`. INTERNAL HYPOTHESIS. -/
def AbcAt (ε₀ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε₀)
```

with `rad n = ∏ p ∈ n.primeFactors, p` (`rad 1 = 1`, `rad 0 = 1` by empty product).
This is `Tier0.AbcAt` in `Tier0/Abc.lean`.

**Which ε₀ each conditional needs** (T4 §0 table):

| problem | ε₀ that suffices | where it is used |
|---|---|---|
| #364 triples | ε₀ = 1/6 | `rad^(7/6) < c` in Cushing–Pascoe Thm 5.2 |
| #366 (a) 2-full → 3-full | any ε₀ < 1/5, e.g. 1/6 | exponent `(1−5ε)/6 > 0` |
| #366 (b) 3-full → 2-full | any ε₀ < 1/5, e.g. 1/6 | same template, exponents swapped |
| #366 (c) 3-full pairs | any ε₀ < 1/2, e.g. 1/6 | exponent `(1−2ε)/3 > 0` |
| #936, `2^n ± 1` | any ε₀ < 1, e.g. 1/2 | `rad(2z) ≤ 2√z` vs `c = 2^n` |
| #936, `n! ± 1` | ε₀ = 1/2 | Cushing–Pascoe Lemma 4.3 |
| #137 (k=3) | ε₀ = 1/6 (any ε₀ < 1/3) | same triple as #364 |

**What would discharge V1:** Alpöge's `AbcInequalityRationals` (V2, effective abc with
`ε = 1/(n+1)`, `K = tower 3 (12n+90)`) implies V1 at every `ε₀ = 1/(n+1)` — hence
at ε₀ = 1/6 (n=5) and ε₀ = 1/2 (n=1) — so if that file lands, every conditional
below lands with it, and each finiteness result additionally gains an explicit
(tower-sized) bound on the largest exception. V1 does **not** imply V0 (the full
∀ε family): the Tier 2 problems (#208 Q1, #145) do not fall from V1, and #850
nonexistence needs V3 (Baker explicit), which is not implied by V2 either.

**The constant is taken nonnegative** (`Tier0.abcAt_nonneg`): applying the
hypothesis to `1 + 1 = 2` gives `2 ≤ K * rad(2)^(1+ε₀)` with a positive
right-hand factor, so `K < 0` is impossible. All bounds below are stated for the
nonnegative `K` this extracts.

---

## 1. What is proved outright (no abc)

The shared radical lemmas — the consumer side of every Tier 0 reduction. All in
`Tier0/Rad.lean`, Lean-checked (see §5).

| lemma | statement | consumers |
|---|---|---|
| L-rad-pow `rad_sq_dvd_of_powerful` | powerful `n` ⇒ `rad n ^ 2 ∣ n` | #364, #366, #936, #137 |
| L-rad-pow `rad_le_sqrt_of_powerful` | powerful `n` ⇒ `rad n ≤ √n` (nat form) | — (nat form of the above) |
| L-rad-pow `rad_sq_le_of_powerful` | powerful `n` ⇒ `(rad n : ℝ)^2 ≤ n` | #364, #366b/c, #936 (all) |
| L-rad-kfull `rad_pow_dvd_of_kfull` | `KFull k n` ⇒ `rad n ^ k ∣ n` | #366 |
| L-rad-kfull `rad_pow_le_of_kfull` | `KFull k n` ⇒ `(rad n : ℝ)^k ≤ n` | #366a/b/c |
| `rad_mul_of_coprime` | coprime `a b` ⇒ `rad (a*b) = rad a * rad b` | #366, #936 factorial |
| `rad_dvd_of_dvd` | `a ∣ b` ⇒ `rad a ∣ rad b` | #364/#137 (triple-product bound) |
| `rad_factorial` | `rad (n!) = primorial n` | #936 factorial |
| `rad_two_pow`, `rad_two_pow_mul_odd` | `rad (2^n) = 2`, `rad (2^n * z) = 2 * rad z` (`z` odd) | #936 exponential |
| `Powerful.mul_consecutive` | `n, n+1, n+2` powerful ⇒ product powerful | #364 (via #137) |
| `coprime_two_pow_of_odd`, `odd_two_pow_add_one`, `odd_two_pow_sub_one` | parity helpers | #936 exponential |

Supporting infrastructure in `Tier0/Abc.lean`, also proved outright (no abc):
`abc_pow_sixth` / `abc_pow_half` (the one `Real.rpow` manipulation each, clearing
denominators: `c ≤ K·R^(7/6)` ⇒ `c^12 ≤ K^12·R^14`; `c ≤ K·R^(3/2)` ⇒
`c^4 ≤ K^4·R^6`), `tail_bound` (from `(x+1)^m ≤ C·(x+1)^j`, `j < m`, get
`x ≤ C` — the common final step of every Tier 0 reduction), `finite_of_forall_real_le`
(a real bound on a set of naturals gives finiteness), `factorial_ge_two_pow`
(`n! ≥ 2^(13(n−8191))` for `n ≥ 8191`), `primorial_pow_mul_lt_factorial_eventually`
(for any fixed `C`, eventually `(n#)^6 · C < n!` — the quantitative L-primorial).

---

## 2. The Tier 0 conditionals

Each entry: the exact Lean theorem, the hypothesis it rests on, the bound it
produces, and the argument in one line. All conclusion types are FINITENESS.

### #137 (k=3) — `n(n+1)(n+2)` powerful

```lean
theorem erdos_137_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n * (n + 1) * (n + 2))}
```

- **Hypothesis:** `AbcAt (1/6)` only. **Bound:** `n ≤ K^12`.
- **Argument (T4 §7, [DERIVED] — mine, not a literature citation; the
  least-certain Tier 0 item):** abc on the triple `(n(n+2), 1, (n+1)²)`
  (L-id-square). `rad(n(n+2)(n+1)²) ≤ rad(n(n+1)(n+2)) ≤ √(n(n+1)(n+2)) <
  (n+1)^{3/2}`, so `((n+1)²)^12 ≤ K^12·(n+1)^21`, and `tail_bound` (m=24, j=21)
  gives `n ≤ K^12`. The shared core is `powerful_prod_bound`, also used by #364.
- **Status:** proved from V1 (see §5). Note: this is finiteness for k=3 only;
  a 3-sub-block of a powerful k-product (k ≥ 4) need not be powerful, so the
  argument does not lift as stated.

### #364 — consecutive powerful triples

```lean
theorem erdos_364_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}
```

- **Hypothesis:** `AbcAt (1/6)` only. **Bound:** `n ≤ K^12`.
- **Argument ([LIT] Cushing–Pascoe [CuPa16] Thm 5.2, re-derived):** the product
  of three consecutive powerful numbers is powerful (`Powerful.mul_consecutive`),
  so #364 is a subset of the #137 set above — same bound, same proof.
- **Status:** proved from V1 (see §5). This is **NOT** nonexistence: the argument
  bounds the size of any triple; it does not show zero triples exist, and it does
  not touch Erdős's stronger gap conjecture `n_{k+2} − n_k > n_k^c`.

### #366(a) — 2-full `n` with `n+1` 3-full

```lean
theorem erdos_366a_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 2 n ∧ KFull 3 (n + 1)}
```

- **Hypothesis:** `AbcAt (1/6)` only. **Bound:** `n ≤ K^36`.
- **Argument ([FORUM + DERIVED] — erdosproblems.com/366 comment by Turturean,
  re-derived firsthand; not a paper):** abc on `(n, 1, n+1)`;
  `rad(n(n+1))^6 ≤ n^3·(n+1)^2`; raising the 12th-power form to the 3rd gives
  `(n+1)^22 ≤ K^36·n^21`; `tail_bound` (m=22, j=21) gives `n ≤ K^36`.
  The exponent `(1−5ε)/6 = 1/36 > 0` at ε=1/6 is the whole point.
- **Status:** proved from V1 (see §5). Finiteness, not nonexistence: (a) could
  still have finitely many examples above `10²⁷`.

### #366(b) — 3-full `n` with `n+1` 2-full (reverse direction)

```lean
theorem erdos_366b_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 3 n ∧ KFull 2 (n + 1)}
```

- **Hypothesis:** `AbcAt (1/6)` only. **Bound:** `n ≤ K^36`.
- **Argument:** same template as (a) with exponents swapped
  (`rad(n(n+1))^6 ≤ n^2·(n+1)^3`, `(n+1)^15 ≤ K^36·n^14`, `tail_bound`
  m=15, j=14). Not the problem as stated — the known examples (8, 9) and
  (12167, 12168) are consistent with finiteness.
- **Status:** proved from V1 (see §5).

### #366(c) — consecutive 3-full pairs

```lean
theorem erdos_366c_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 3 n ∧ KFull 3 (n + 1)}
```

- **Hypothesis:** `AbcAt (1/6)` only. **Bound:** `n ≤ K^12`.
- **Argument ([DERIVED], same template):** `rad(n(n+1))^3 ≤ n(n+1)` and
  `rad(n(n+1))^2 ≤ n(n+1)` (the product is itself powerful), so
  `(n+1)^7 ≤ K^12·n^5`; `tail_bound` (m=7, j=5) gives `n ≤ K^12`.
- **Status:** proved from V1 (see §5). Finiteness, not nonexistence — it does not
  prove Erdős's expectation that there are no such pairs.

### #936, exponential family — `2^n + 1` powerful

```lean
theorem erdos_936_exp_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n + 1)}
```

- **Hypothesis:** `AbcAt (1/2)` only. **Bound:** `n ≤ 64·K^4`.
- **Argument ([LIT] CrowdMath [Cr20] Thm 2.3):** abc on `(2^n, 1, 2^n+1)`;
  `rad(2^n·(2^n+1)) = 2·rad(2^n+1)` (odd `z`), so `rad^2 ≤ 4z` and
  `z^4 ≤ 64·K^4·z^3`, hence `z ≤ 64·K^4` and `n ≤ 2^n < z`.
  (`n = 0` gives `2`, not powerful — discharged by direct contradiction.)
- **Status:** proved from V1 (see §5).

### #936, exponential family — `2^n - 1` powerful

```lean
theorem erdos_936_exp_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n - 1)}
```

- **Hypothesis:** `AbcAt (1/2)` only. **Bound:** `n ≤ 64·K^4`.
- **Argument ([DERIVED], T4 §5.3):** abc on `(2^n−1, 1, 2^n)`; same radical
  estimate `rad(2z) ≤ 2√z`; `(2^n)^4 ≤ 64·K^4·(2^n)^3` gives `2^n ≤ 64·K^4`.
  (`n = 0` gives `2^0−1 = 0`, powerful vacuously — it is one bounded point.)
- **Status:** proved from V1 (see §5).

### #936, factorial family — `n! + 1` powerful

```lean
theorem erdos_936_factorial_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial + 1)}
```

- **Hypothesis:** `AbcAt (1/2)` only. **Bound:** the `N` from
  `primorial_pow_mul_lt_factorial_eventually (K^4)`.
- **Argument ([LIT] Cushing–Pascoe [CuPa16] Thm 4.1, `k = 1`):** abc on
  `(n!, 1, n!+1)`; `rad(n!·(n!+1)) = (n#)·rad(n!+1) ≤ (n#)·√x`, so
  `x ≤ K^4·(n#)^6` with `x = n!+1 > n!` — contradicting
  `(n#)^6·K^4 < n!` eventually.
- **Status:** proved from V1 (see §5).

### #936, factorial family — `n! - 1` powerful

```lean
theorem erdos_936_factorial_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial - 1)}
```

- **Hypothesis:** `AbcAt (1/2)` only. **Bound:** `N + 2` with `N` as above.
- **Argument ([LIT] same source):** abc on `(n!−1, 1, n!)`; same estimate;
  `(n!)^4 ≤ K^4·(n#)^6·(n!)^3` gives `n! ≤ K^4·(n#)^6`, contradicting the
  eventual lemma. (`n = 0, 1` give `n!−1 = 0`, powerful vacuously — bounded
  points, handled by the `N + 2` bound.)
- **Status:** proved from V1 (see §5).

---

## 3. What is NOT proved here (spec'd only, or out of scope)

### Fixed-`k` factorial form — spec'd, not proved

```lean
def Erdos936FactorialFixedK (k : ℕ) : Prop :=
  Set.Finite {x : ℕ | Powerful x ∧ ∃ n : ℕ,
    (x : ℤ) - (n.factorial : ℤ) ≤ k ∧ (n.factorial : ℤ) - (x : ℤ) ≤ k}
```

Cushing–Pascoe Thm 4.1 in full ("finitely many powerful `x` with `|x − n!| ≤ k`",
any fixed `k`) is **stated as a `def` only** in `Tier0/Conditionals.lean` — no
theorem, no `sorry`. The `j ≠ 0` cases follow the `±1` arguments above; the
remaining `x = n!` case needs Bertrand's postulate + Legendre's formula (a prime
in `(n/2, n]` occurs exactly once in `n!`, so `n!` is not powerful for `n ≥ 7`) —
a separate work package. Do not cite the `±1` theorems as the full Thm 4.1.

### Out of scope for DZ-3 (Tier 1–3, not Tier 0)

- **#850 finiteness** (Tier 1): needs plain abc in its ∀ε form for the
  Balasubramanian et al. argument, or V1 with any ε₀ < 1 via the weak
  L-supp-diff form — not formalised here.
- **#850 nonexistence** (Tier 3): needs V3 (Baker explicit, `c < R^{7/4}`),
  which is not in Alpöge's files and not implied by V2. Separate dependency.
- **#208 Q1, #145** (Tier 2): need the full ∀ε family (V0) + Granville's
  counting-squarefrees lemma (L-granville) — a real analytic-number-theory
  theorem, not a radical estimate. Separate work package.
- **Nonexistence in any form** for #364, #366, #936: abc gives finiteness only,
  by the T4 §8.3 negative edges. #208 Q2, #365 count, #938, Brocard's exact list
  are not implied by any abc variant.

---

## 4. How the pieces fit (dependency graph, Lean level)

```
Tier0/Rad.lean  (outright; exit 0, standard axioms)
  rad_sq_dvd_of_powerful / rad_pow_dvd_of_kfull / rad_mul_of_coprime /
  rad_dvd_of_dvd / rad_factorial / rad_two_pow_mul_odd / Powerful.mul_consecutive
        │
Tier0/Abc.lean  (outright except the AbcAt hypothesis itself)
  AbcAt (def) ──► abc_pow_sixth / abc_pow_half ──► tail_bound
  primorial_pow_mul_lt_factorial_eventually (needs primorial_le_four_pow, Chebyshev-level)
        │
Tier0/Conditionals.lean  (all conditional on AbcAt (1/6) or AbcAt (1/2))
  powerful_prod_bound ──► erdos_137_finite_of_abc, erdos_364_finite_of_abc
  erdos_366a/b/c_finite_of_abc
  erdos_936_exp_plus/minus_of_abc, erdos_936_factorial_plus/minus_of_abc
```

Single-ε shape throughout: no theorem here uses more than one fixed `ε₀`, and
none uses an explicit `K`. If Alpöge's Rationals file (V2) lands, every
conditional here is discharged at once (V2 ⇒ V1 at ε₀ = 1/6, 1/2), with
tower-sized explicit bounds.

---

## 5. Certification status

Toolchain: Lean v4.35.0-rc2, Mathlib rev `0653561` (same pin as the rest of the
Erdős portfolio). Checks are single-file `lean` runs with `LEAN_PATH` from
`~/workspace/alpoge-statements/triage/elab/leanpath.txt` plus the `tier0/` dir
for the local `Tier0.*` imports. Logs in `checks/`.

| file | status | evidence |
|---|---|---|
| `Tier0/Rad.lean` | **LEAN-CHECKED** | exit 0, 0 sorry, all 11 `#print axioms` = `[propext, Classical.choice, Quot.sound]` (`checks/Rad.log`) |
| `Tier0/Abc.lean` | **LEAN-CHECKED** (Dec 9, 13:07) | exit 0, 0 errors, 0 warnings, 0 sorry, all 6 `#print axioms` = standard only (`checks/Abc.log`); olean built (300096 bytes) |
| `Tier0/Conditionals.lean` | **LEAN-CHECKED** (Dec 9, ~14:00) | exit 0, 0 errors, 0 warnings, 0 sorryAx, all 14 `#print axioms` = standard only (`checks/Conditionals2.log`); every conditional below is proved from its stated V1 hypothesis. Fixes vs the first (failed) check: `abcAt_nonneg` linarith cast mismatch (`exact_mod_cast` + `lt_of_not_ge` for the deprecated `push_neg`); `powerful_prod_bound` cast-of-product ascriptions; 366c single-step `calc` replaced by direct `exact mul_le_mul` (a single-step `calc` followed by more tactics breaks this toolchain's parser — it swallows following lines; multi-step calcs terminate fine); `hcast` cast-normalization after `rw [hR] at habc` in all four #936 proofs; exp-minus `2 ≤ 2^n` fact before the `omega` for `0 < 2^n - 1`; `Nat.factorial 2` for the `2.factorial` parse error; `rw [not_lt] at hnN` for the deprecated `push_neg` in both factorial proofs. |

All three Tier 0 files are now Lean-checked. The conditionals are proved from their
stated V1 hypotheses (`AbcAt (1/6)` for #364, #366, #137 k=3; `AbcAt (1/2)` for
#936) — conditional theorems, internal research outputs only, NOT submissions
(PR #15 gate: full unconditional only).
