import Superpoly
import Window
set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows.Height.Pade

/-- A short nonzero value at linear cost and the attained least positive
    value at superpolynomial cost, both on the same sequence. -/
theorem two_scales : ∃ C : ℕ → ℕ, StrictMono C ∧ ∀ j : ℕ,
    Hit (C j) (2*(C j:ℤ)) ∧ Hard (C j) j := by
  obtain ⟨C,hm,h⟩ := superpolynomial
  exact ⟨C,hm,fun j => ⟨hit_of_dvd (h j).1 (h j).2.1,h j⟩⟩

#print axioms two_scales
end Tier0.FermatRows.Height.Pade
