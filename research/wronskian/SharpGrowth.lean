import PastenGrowth
import TwoSites

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.Pasten
open Real

theorem upper_absorb {η : ℝ} (hη : 0<η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ((3*m*2^m:ℕ):ℝ) < ((2^m:ℕ):ℝ)^(1+η) := by
  obtain ⟨m₀,hm⟩ := absorb (η*log 2) (log 3) (mul_pos hη (log_pos (by norm_num)))
  refine ⟨m₀,fun m h => ?_⟩
  obtain ⟨hp,hl⟩ := hm m h
  push_cast
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_pow]
  linarith only [hl]

def Eligible (r c : ℕ) (ψ : ℕ → ℤ) : Prop :=
  AdditiveAt ψ 1 (c-1) c ∧ wr ψ 1 (c-1) ≠ 0 ∧ (active ψ (c-1)).card ≤ r

/-- Uniform lower bound and an explicit upper witness on the same family.
The upper witness uses just 2 and 3, and has no active prime on c-1. -/
theorem sharp_growth (r : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ n : ℕ, 0<n ∧ ∀ K : ℝ, 0<K → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := 2*k*n
      let c := (2:ℕ)^m
      1<c ∧
      (∀ ψ, Eligible r c ψ → K*(c:ℝ)^(1-η) < (ψ 2).natAbs) ∧
      Eligible 0 c (pair (c-1) m) ∧
      (∀ p, ((pair (c-1) m p).natAbs:ℝ) < (c:ℝ)^(1+η)) := by
  obtain ⟨n,hn,ha⟩ := coordinate_growth r hη
  obtain ⟨m₀,hm₀⟩ := upper_absorb hη
  refine ⟨n,hn,fun K hK => ?_⟩
  obtain ⟨l,hl⟩ := ha K hK
  refine ⟨l+m₀+1,fun k hk => ?_⟩
  let m := 2*k*n
  have hkm : 2*k ≤ m := Nat.le_mul_of_pos_right _ hn
  have hm : 0<m := by omega
  have he : Even m := ⟨k*n, by unfold m; ring⟩
  have ht := hl (2*k) (by omega)
  rw [← pow_mul] at ht
  have hc : 1<2^m := ht.1
  obtain ⟨hadd,hw,hem,_,hb⟩ := two_sites (b:=2^m-1) hm he (by omega)
  refine ⟨hc,fun ψ h => ht.2 ψ h.1 h.2.1 h.2.2,⟨hadd,hw,?_⟩,fun p => ?_⟩
  · rw [hem,Finset.card_empty]
  · exact lt_of_le_of_lt (by exact_mod_cast hb p) (hm₀ m (by omega))

#print axioms upper_absorb
#print axioms sharp_growth
end Tier0.Pasten
