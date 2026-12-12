import PrimeCoordinate
import Budget

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten
open Real Finset FermatRows
open scoped Classical

variable {k n r : ℕ} {ψ : ℕ → ℤ}

theorem active_subset (ψ : ℕ → ℤ) (b : ℕ) :
    active ψ b ⊆ b.primeFactors.filter (fun p => ψ p ≠ 0) := by
  intro p hp
  obtain ⟨hm,hnd⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hm, fun he => hnd ?_⟩
  simp [coeff,he]

theorem active_log (hk : 0<k) (hn : 0<n)
    (hs : (active ψ ((2^k)^n-1)).card ≤ r) :
    log (den ψ ((2^k)^n-1)) ≤
      (r:ℝ)*((n.totient:ℝ)*((k:ℝ)*log 2) + 2^n + log 2) := by
  let c := (2^k:ℕ)^n
  let b := c-1
  let P := fun p : ℕ => p ∈ active ψ b
  have hc : 1<c := near_power hk hn
  have ht : 1*b*c ≠ 0 := by
    have hb : 0<b := by unfold b; omega
    positivity
  have hsub : b.primeFactors ⊆ (1*b*c).primeFactors :=
    Nat.primeFactors_mono (by rw [one_mul]; exact dvd_mul_right _ _) ht
  have he : support P (1*b*c) = active ψ b := by
    ext p
    have hf (F : ℕ → Prop) (t : ℕ) : p ∈ support F t ↔ p ∈ t.primeFactors ∧ F p := mem_filter
    rw [hf]
    exact ⟨And.right,fun h => ⟨hsub (mem_filter.mp h).1,h⟩⟩
  have hu := cost_bound hk hn P (r:=r) (by change (support P (1*b*c)).card ≤ r; rw [he]; exact hs)
  change log (cost P (1*b*c)) ≤ _ at hu
  unfold cost at hu
  rw [he] at hu
  exact hu

/-- Exact finite tradeoff before any asymptotic absorption. -/
theorem budget (hk : 0<k) (hn : 0<n)
    (h : AdditiveAt ψ 1 ((2^k)^n-1) ((2^k)^n))
    (hw : Pasten.wr ψ 1 ((2^k)^n-1) ≠ 0)
    (hs : (active ψ ((2^k)^n-1)).card ≤ r) :
    ψ 2 ≠ 0 ∧ ((n:ℝ)-r*n.totient)*log 2*k ≤
      log (ψ 2).natAbs + log k + log n + log 2 + r*(2^n + log 2) := by
  let c := (2^k:ℕ)^n
  let b := c-1
  have hc : 1<c := near_power hk hn
  have hb : 0<b := by unfold b; omega
  have hpow : c=2^(k*n) := (pow_mul _ _ _).symm
  have hs' : 1+b=2^(k*n) := by rw [← hpow]; unfold b; omega
  have h' : AdditiveAt ψ 1 b (2^(k*n)) := by rw [← hpow]; exact h
  obtain ⟨hne,hbnd⟩ := coordinate_lower Nat.prime_two (Nat.mul_pos hk hn) hb hs' h' hw
  refine ⟨hne,?_⟩
  have hnz := Int.natAbs_pos.mpr hne
  have hd := Nat.pos_of_dvd_of_pos (den_dvd ψ b) hb
  have hcb : c≤2*b := by unfold b; omega
  have hu : (c:ℝ) ≤ 2*((den ψ b:ℝ)*(k*(n:ℝ)*(ψ 2).natAbs)) := by
    exact_mod_cast hcb.trans (Nat.mul_le_mul_left 2 hbnd)
  have hc' : 0<c := by omega
  have hl := log_le_log (by positivity : 0<(c:ℝ)) hu
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      hpow,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at hl
  have hden : log (den ψ b) ≤
      (r:ℝ)*((n.totient:ℝ)*((k:ℝ)*log 2) + 2^n + log 2) := active_log hk hn hs
  linarith only [hl,hden]

#print axioms active_subset
#print axioms active_log
#print axioms budget
end Tier0.Pasten
