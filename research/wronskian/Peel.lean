import FermatRows
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows

/-- A prime is removable from a common factor if an available row
has a unit quotient at that prime. -/
def Witness (I : Ideal ℤ) (t : ℤ) (p : ℕ) : Prop :=
  ∃ w ∈ I, ∃ k : ℤ, (p:ℤ)*w = t*k ∧ ¬ (p:ℤ) ∣ k

theorem combine {I : Ideal ℤ} {x y d : ℤ} (h : IsCoprime x y)
    (hx : x*d ∈ I) (hy : y*d ∈ I) : d ∈ I := by
  obtain ⟨a,b,hab⟩ := h
  have he : a*(x*d) + b*(y*d) = d := by rw [← mul_assoc, ← mul_assoc, ← add_mul, hab, one_mul]
  exact he ▸ I.add_mem (I.mul_mem_left a hx) (I.mul_mem_left b hy)

theorem witness_coeff {I : Ideal ℤ} {s : Finset ℕ} {d t : ℤ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : t = ((∏ p ∈ s, p : ℕ) : ℤ)*d)
    {p : ℕ} (hps : p ∈ s) (hw : Witness I t p) :
    ∃ u : ℤ, IsCoprime (p:ℤ) u ∧ u*d ∈ I := by
  obtain ⟨w,hw,k,hk,hnd⟩ := hw
  let m := ∏ q ∈ s.erase p, q
  have hpm : p.Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hne,hqs⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes (hs p hps) (hs q hqs)).mpr (Ne.symm hne)
  have hpk : IsCoprime (p:ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact (hs p hps).coprime_iff_not_dvd.mpr (fun h => hnd (Int.natCast_dvd.mpr h))
  refine ⟨(m:ℤ)*k, hpm.isCoprime.mul_right hpk, ?_⟩
  have he : (∏ q ∈ s, q) = m*p := (s.prod_erase_mul (fun i => i) hps).symm
  have hw' : w = (m:ℤ)*k*d := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (hs p hps).ne_zero)
    rw [hk,ht,he,Nat.cast_mul]
    ring
  exact hw' ▸ hw

/-- Bézout removes all the distinct primes simultaneously. -/
theorem peel {I : Ideal ℤ} {s : Finset ℕ} {d t : ℤ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : t = ((∏ p ∈ s, p : ℕ) : ℤ)*d)
    (base : t ∈ I) (rows : ∀ p ∈ s, Witness I t p) : d ∈ I := by
  have aux (u : Finset ℕ) (hu : u ⊆ s) (hm : ((∏ q ∈ u, q : ℕ) : ℤ)*d ∈ I) : d ∈ I := by
    induction u using Finset.induction_on with
    | empty => simpa using hm
    | @insert p v hp ih =>
      have hps := hu (Finset.mem_insert_self p v)
      obtain ⟨z,hz,hmem⟩ := witness_coeff hs ht hps (rows p hps)
      exact ih (Finset.Subset.trans (Finset.subset_insert p v) hu) (combine hz
        (by simpa only [Finset.prod_insert hp, Nat.cast_mul, mul_assoc] using hm)
        (by rw [mul_left_comm]; exact I.mul_mem_left _ hmem))
  exact aux s (Finset.Subset.refl _) (ht ▸ base)

#print axioms combine
#print axioms witness_coeff
#print axioms peel
end Tier0.FermatRows
