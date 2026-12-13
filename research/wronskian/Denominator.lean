import ExactSpan

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.Pasten
open Finset
open scoped Classical

/-- The integral value of Pasten's derivative on a natural number.
Only prime coordinates of ψ are read. -/
noncomputable def coeff (ψ : ℕ → ℤ) (n p : ℕ) := (n.factorization p : ℤ) * ψ p

noncomputable def deriv (ψ : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℤ) * coeff ψ n p

noncomputable def active (ψ : ℕ → ℤ) (n : ℕ) :=
  n.primeFactors.filter (fun p : ℕ => ¬ (p:ℤ) ∣ coeff ψ n p)

noncomputable def den (ψ : ℕ → ℤ) (n : ℕ) := ∏ p ∈ active ψ n, p

def AdditiveAt (ψ : ℕ → ℤ) (a b c : ℕ) : Prop :=
  deriv ψ a + deriv ψ b = deriv ψ c

noncomputable def wr (ψ : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (a:ℤ)*deriv ψ b - (b:ℤ)*deriv ψ a

variable {n p : ℕ} {ψ : ℕ → ℤ} {t : ℤ}

theorem den_dvd (ψ : ℕ → ℤ) (n : ℕ) : den ψ n ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset (fun p : ℕ => ¬ (p:ℤ) ∣ coeff ψ n p) n.primeFactors)).trans
    (Nat.prod_primeFactors_dvd n)

theorem single_term (hp : p ∈ n.primeFactors) (z : ℤ) :
    (n:ℤ) ∣ ((n / p : ℕ) : ℤ) * z ↔ (p:ℤ) ∣ z := by
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    (Nat.pos_of_mem_primeFactors hp)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_dvd]
  conv_lhs => lhs; rw [← Nat.div_mul_cancel hd]
  exact Nat.mul_dvd_mul_iff_left hpos

/-- Multiply by every other prime to isolate a single residue. -/
theorem isolate (hp : p ∈ n.primeFactors) (h : (n:ℤ) ∣ t * deriv ψ n) :
    (p:ℤ) ∣ t * coeff ψ n p := by
  let M := ∏ q ∈ n.primeFactors.erase p, q
  have hcp : p.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hne,hqm⟩ := mem_erase.mp hq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hqm)).mpr hne.symm
  let f := fun q => ((n / q : ℕ):ℤ) * ((M:ℤ)*(t*coeff ψ n q))
  have hs : (n:ℤ) ∣ ∑ q ∈ n.primeFactors, f q := by
    suffices he : (∑ q ∈ n.primeFactors, f q) = (M:ℤ)*(t*deriv ψ n) by rw [he]; exact dvd_mul_of_dvd_right h _
    unfold deriv
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun q _ => by unfold f; ring
  have hr : (n:ℤ) ∣ ∑ q ∈ n.primeFactors.erase p, f q := by
    apply dvd_sum
    intro q hq
    apply (single_term (mem_erase.mp hq).2 _).mpr
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (dvd_prod_of_mem (fun i => i) hq)) _
  rw [← sum_erase_add _ _ hp] at hs
  exact hcp.isCoprime.dvd_of_dvd_mul_left ((single_term hp _).mp ((dvd_add_right hr).mp hs))

/-- The reduced denominator of dψ(n)/n. No cancellation between
distinct prime coordinates can change the active set. -/
theorem den_iff : (n:ℤ) ∣ t * deriv ψ n ↔ (den ψ n:ℤ) ∣ t := by
  constructor
  · intro h
    unfold den
    rw [Nat.cast_prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hne).isCoprime
    · intro p hp
      obtain ⟨hm,hnd⟩ := mem_filter.mp hp
      have hh := isolate hm h
      rw [Int.natCast_dvd, Int.natAbs_mul] at hh
      exact Int.natCast_dvd.mpr (((Nat.prime_of_mem_primeFactors hm).dvd_mul.mp hh).resolve_right
        (fun hh => hnd (Int.natCast_dvd.mpr hh)))
  · intro hd
    unfold deriv
    rw [mul_sum]
    apply dvd_sum
    intro p hp
    rw [mul_left_comm]
    apply (single_term hp _).mpr
    by_cases hu : (p:ℤ) ∣ coeff ψ n p
    · exact dvd_mul_of_dvd_right hu _
    · have hpd : p ∣ den ψ n := dvd_prod_of_mem (fun q => q)
        (show p ∈ active ψ n from mem_filter.mpr ⟨hp,hu⟩)
      exact dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr hpd).trans hd) _

#print axioms den_dvd
#print axioms single_term
#print axioms isolate
#print axioms den_iff
end Tier0.Pasten
