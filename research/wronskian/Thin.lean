import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open Finset Real

theorem large_support (L : ℝ) :
    ∃ n : ℕ, 0<n ∧ L < ∑ p ∈ n.primeFactors, (1:ℝ)/p := by
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, L < ∑ p ∈ s, (1:ℝ)/(p:ℕ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by change 0 ≤ (1:ℝ)/(p:ℕ); positivity) h)
  let n := ∏ p ∈ s, (p:ℕ)
  have hn : 0<n := prod_pos fun p _ => p.prop.pos
  refine ⟨n,hn,hs.trans_le ?_⟩
  have hsub : s.image (fun p : Nat.Primes => (p:ℕ)) ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact Nat.mem_primeFactors.mpr ⟨p.prop,dvd_prod_of_mem (fun p : Nat.Primes => (p:ℕ)) hp,hn.ne'⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℝ)/p) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image (by intro p _ q _ he; exact Subtype.ext he)] at h
  exact h

theorem thin (L : ℝ) (hL : 0<L) :
    ∃ n : ℕ, 0<n ∧ L * (n.totient:ℝ) < n := by
  obtain ⟨n,hn,hs⟩ := large_support (log L)
  have he : (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have ht := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at ht
    exact ht
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : (0:ℝ)<1-(p:ℝ)⁻¹ := by
    have h : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hs' : (∑ p ∈ n.primeFactors, log (1-(p:ℝ)⁻¹)) ≤
      -(∑ p ∈ n.primeFactors, (1:ℝ)/p) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun p hp => by
      rw [one_div]
      linarith only [log_le_sub_one_of_pos (hpos p hp)]
  refine ⟨n,hn,?_⟩
  rw [he]
  have hprod := prod_pos hpos
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hL.ne' (by positivity), Real.log_mul (by positivity) hprod.ne',
    Real.log_prod (fun p hp => (hpos p hp).ne')]
  linarith

#print axioms large_support
#print axioms thin
end Tier0.FermatRows
