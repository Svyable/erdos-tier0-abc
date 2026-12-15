import Superpoly
import SecondThreshold
set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows.Height.Pade

/-- A short nonzero value at linear cost and the attained least positive
    value at superpolynomial cost, both on the same sequence. -/
theorem two_scales : ∃ C : ℕ → ℕ, StrictMono C ∧ ∀ j : ℕ,
    Hit (C j) (2*(C j:ℤ)) ∧ Hard (C j) j := by
  obtain ⟨C,hm,h⟩ := superpolynomial
  exact ⟨C,hm,fun j => ⟨hit_of_dvd (h j).1 (h j).2.1,h j⟩⟩

/-- Both exact linear thresholds and the minimum positive value with
    superpolynomial representation cost on a single increasing sequence. -/
theorem exact_scales : ∃ C : ℕ → ℕ, StrictMono C ∧ ∀ j : ℕ,
    Hard (C j) j ∧ Spectrum (C j) ∧
      (∀ H : ℤ, Hit (C j) H ↔ 29*(↑((C j-1)/15):ℤ)+2 ≤ 7*H) ∧
      (∀ H : ℤ, DeepHit (C j) H ↔ Three.UnitBudget (↑((C j-1)/15):ℤ) H) := by
  obtain ⟨C,hm,h⟩ := superpolynomial_sharp
  refine ⟨C,hm,fun j => ?_⟩
  obtain ⟨hs,hh⟩ := h j
  exact ⟨hh,spectrum hh.1 hh.2.1 hs,exact_hit hh.1 hh.2.1 hs,
    exact_deep hh.1 hh.2.1 hs⟩

#print axioms exact_scales
#print axioms two_scales
end Tier0.FermatRows.Height.Pade
