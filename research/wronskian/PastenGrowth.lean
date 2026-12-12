import CoordinateBudget
import Thin

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.Pasten
open Real FermatRows

theorem absorb (D E : ℝ) (hd : 0<D) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 0<k ∧ log k + E < D*k := by
  have hp : 0<D/2 := half_pos hd
  obtain ⟨m,hm⟩ := exists_nat_gt ((E - log (D/2))/(D/2))
  refine ⟨m+1,fun k hk => ⟨by omega,?_⟩⟩
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hl := log_le_sub_one_of_pos (mul_pos hp hk')
  rw [log_mul hp.ne' hk'.ne'] at hl
  have hg := (div_lt_iff₀ hp).mp
    (hm.trans_le (by exact_mod_cast (show m≤k by omega) : (m:ℝ)≤k))
  linarith only [hl,hg]

/-- The single 2-coordinate exceeds every constant times c^(1-η).
Only denominator-active primes on b are charged. -/
theorem coordinate_growth (r : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ n : ℕ, 0<n ∧ ∀ K : ℝ, 0<K → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let c := (2^k:ℕ)^n
      1<c ∧ ∀ ψ : ℕ → ℤ, AdditiveAt ψ 1 (c-1) c → wr ψ 1 (c-1) ≠ 0 →
        (active ψ (c-1)).card ≤ r → K*(c:ℝ)^(1-η) < (ψ 2).natAbs := by
  obtain ⟨n,hn,ht⟩ := thin (((r:ℝ)+1)/η) (by positivity)
  have hφ : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hη] at ht
  let D := (η*n-(r:ℝ)*n.totient)*log 2
  have hd : 0<D := mul_pos (by linarith only [ht,hφ]) (log_pos (by norm_num))
  refine ⟨n,hn,fun K hK => ?_⟩
  let E := log K + log n + log 2 + r*(2^n + log 2)
  obtain ⟨k₀,h₀⟩ := absorb D E hd
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨hk',hl⟩ := h₀ k hk
  have hc := near_power hk' hn
  refine ⟨hc,fun ψ h hw hs => ?_⟩
  obtain ⟨hne,hb⟩ := budget hk' hn h hw hs
  have hp := Int.natAbs_pos.mpr hne
  have hcp : (0:ℝ)<↑((2^k:ℕ)^n) := by positivity
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hK.ne' (by positivity), log_rpow hcp,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,log_pow,log_pow]
  unfold D E at hl
  linarith only [hl,hb]

#print axioms absorb
#print axioms coordinate_growth
end Tier0.Pasten
