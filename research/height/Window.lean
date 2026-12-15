import Obstruction
import Sharp

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height

/-- Height H buys a genuine nonzero short combination, using any subset
    of the primes of the primitive triple. -/
def Hit (c : ℕ) (H : ℤ) : Prop :=
  1 ≤ H ∧ ∃ (s : Finset ℕ) (u v : ℕ → ℤ),
    Active s u v H ∧ (∀ p ∈ s, p ∣ (c-1)*c) ∧
    let b := (↑(c-1):ℤ)
    total b s u v ≠ 0 ∧ 6 * |total b s u v| < b*(b+1)

theorem hit_of_dvd {c : ℕ} (hc : 1 < c) (hdiv : 15 ∣ c-1) :
    Hit c (2*(c:ℤ)) := by
  obtain ⟨t,ht⟩ := hdiv
  have ht' : (↑(c-1):ℤ) = 15*(t:ℤ) := by exact_mod_cast ht
  obtain ⟨hact,hw,hu⟩ := sharp_upper (t:=(t:ℤ)) (by omega)
  refine ⟨by omega,{3,5},left t,right t,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hact p hp
    exact ⟨h1,h2,by omega,by omega⟩
  · intro p hp
    have hd : p ∣ 15 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> decide
    exact dvd_mul_of_dvd_left (hd.trans ⟨t,ht⟩) _
  · dsimp only
    rw [ht']
    exact ⟨hw,hu⟩

theorem fifteen (m : ℕ) : 15 ∣ (16:ℕ)^m-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 1 ≤ (16:ℕ)^m := Nat.one_le_pow m 16 (by decide)
    rw [pow_succ]
    omega

/-- A nonvacuous height window, including a constructive upper witness.
    Exponents n are fixed along the sequence. -/
theorem height_window {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let c := (2^(4*k):ℕ)^n
      1 < c ∧ Hit c (2*(c:ℤ)) ∧ ∀ H : ℤ, Hit c H → (c:ℝ)^(1-η) < H := by
  obtain ⟨n,hn,d,hfloor⟩ := floor_family hη
  refine ⟨n,hn,d+1,fun k hk => ?_⟩
  have hc := pow_two (by omega : 0<4*k) hn
  refine ⟨hc,hit_of_dvd hc ?_,?_⟩
  · rw [← pow_mul,Nat.mul_assoc,pow_mul]
    exact fifteen (k*n)
  · rintro H ⟨hH,s,u,v,hs,hd,hne,hw⟩
    exact hfloor (4*k) (by omega) s u v H hs hH hd hne hw

#print axioms hit_of_dvd
#print axioms fifteen
#print axioms height_window
end Tier0.FermatRows.Height
