import SecondThreshold
set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height.Pade

theorem witness_smooth : Smooth 154982971 := by
  intro p hp _ hd
  rw [show (154982971-1:ℕ)*154982971 =
    (2*3*3*3*3*3*5*23*47*59)*(11*11*11*13*13*13*53) by decide] at hd
  simp only [hp.dvd_mul] at hd
  have h : p ≤ 59 := by
    rcases hd with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|((((((h|h)|h)|h)|h)|h)|h) <;>
      exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  have h' : 8*(p:ℤ) ≤ 8*59 := by omega
  exact (pow_le_pow_left₀ (by positivity) h' 3).trans_lt (by decide)

/-- Removing the parity cost predicts a hit one step too soon, even with
    all primes allowed and with the adjacent primes 11 and 13 available. -/
theorem parity_witness :
    34*(↑((154982971-1:ℕ)/15):ℤ)+1 ≤ 7*50184962 ∧
    ¬DeepHit 154982971 50184962 ∧ DeepHit 154982971 50184963 := by
  rw [exact_deep (by decide) (by decide) witness_smooth,
      exact_deep (by decide) (by decide) witness_smooth]
  unfold Three.UnitBudget
  decide

#print axioms witness_smooth
#print axioms parity_witness
end Tier0.FermatRows.Height.Pade
