import Peel
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open scoped Classical

def generators (P : ℕ → Prop) (a b c : ℕ) : Set ℤ :=
  {w | ∃ p : ℕ, p.Prime ∧ P p ∧
    (w = row p a b c ∨ w = row p a c b)}

noncomputable def lattice (P : ℕ → Prop) (a b c : ℕ) : Ideal ℤ :=
  Ideal.span (generators P a b c)

noncomputable def support (P : ℕ → Prop) (t : ℕ) := t.primeFactors.filter P
noncomputable def cost (P : ℕ → Prop) (t : ℕ) : ℕ := ∏ p ∈ support P t, p
noncomputable def least (P : ℕ → Prop) (t : ℕ) : ℕ := t / cost P t

theorem cost_dvd (P : ℕ → Prop) (t : ℕ) : cost P t ∣ t :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset P t.primeFactors)).trans
    (Nat.prod_primeFactors_dvd t)

theorem cost_mul_least (P : ℕ → Prop) (t : ℕ) : cost P t * least P t = t :=
  Nat.mul_div_cancel' (cost_dvd P t)

variable {P : ℕ → Prop} {a b c p : ℕ}

theorem two_rows (hp : p.Prime) (hP : P p) :
    row p a b c ∈ lattice P a b c ∧ row p a c b ∈ lattice P a b c :=
  ⟨Ideal.subset_span (show row p a b c ∈ generators P a b c from ⟨p,hp,hP,Or.inl rfl⟩),
   Ideal.subset_span (show row p a c b ∈ generators P a b c from ⟨p,hp,hP,Or.inr rfl⟩)⟩

/-- At prime three the two differences give T*a and T*b exactly. -/
theorem base_three (hbase : P 3) (hab : a.Coprime b) (hc : a+b=c) :
    ((a*b*c : ℕ) : ℤ) ∈ lattice P a b c := by
  let I := lattice P a b c
  have he : (a:ℤ)+b=c := by exact_mod_cast hc
  obtain ⟨h₁,h₂⟩ := two_rows (a:=a) (b:=b) (c:=c) Nat.prime_three hbase
  simp only [row, if_neg (by decide : (3:ℕ) ≠ 2)] at h₁ h₂
  have hw := wr_three a b
  have hv := wr_three a c
  have hA : wr 3 a b - wr 3 a c = (a:ℤ)*((a*b*c : ℕ):ℤ) := by
    push_cast
    rw [← he] at hv ⊢
    linarith only [hw,hv]
  have hB : -wr 3 a c - 2 * wr 3 a b = (b:ℤ)*((a*b*c : ℕ):ℤ) := by
    push_cast
    rw [← he] at hv ⊢
    linarith only [hw,hv]
  apply combine hab.isCoprime
  · rw [← hA]
    exact I.sub_mem h₁ h₂
  · rw [← hB]
    exact I.sub_mem (I.neg_mem h₂) (I.mul_mem_left _ h₁)

/-- The corrected pair at 2 also suffices as the starting point. -/
theorem base_two (h2 : P 2) (hab : a.Coprime b) (hc : a+b=c) :
    ((a*b*c : ℕ) : ℤ) ∈ lattice P a b c := by
  let I := lattice P a b c
  have he : (a:ℤ)+b=c := by exact_mod_cast hc
  obtain ⟨h₁,h₂⟩ := two_rows (a:=a) (b:=b) (c:=c) Nat.prime_two h2
  simp only [row] at h₁ h₂
  have hw := clear_wr Nat.prime_two a b
  have hv := clear_wr Nat.prime_two a c
  norm_num at hw hv
  have hA : 2*((c:ℤ)*wr 2 a b) - 2*((b:ℤ)*wr 2 a c) = (a:ℤ)*((a*b*c : ℕ):ℤ) := by
    push_cast
    rw [mul_left_comm 2, hw, mul_left_comm 2, hv, ← he]
    ring
  have hB : -(2*((b:ℤ)*wr 2 a c)) = (b:ℤ)*((a*b*c : ℕ):ℤ) := by
    push_cast
    rw [mul_left_comm 2, hv, ← he]
    ring
  apply combine hab.isCoprime
  · rw [← hA]
    exact I.sub_mem (I.mul_mem_left _ h₁) (I.mul_mem_left _ h₂)
  · rw [← hB]
    exact I.neg_mem (I.mul_mem_left _ h₂)

theorem base_mem (h : P 2 ∨ P 3) (hab : a.Coprime b) (hc : a+b=c) :
    ((a*b*c : ℕ) : ℤ) ∈ lattice P a b c :=
  h.elim (fun ht => base_two ht hab hc) (fun ht => base_three ht hab hc)

theorem relation (hc : a+b=c) :
    (c:ℤ) ∣ (a:ℤ)+b ∧ (b:ℤ) ∣ (a:ℤ)-c := by
  have he : (a:ℤ)+b=c := by exact_mod_cast hc
  exact ⟨he ▸ dvd_refl _, ⟨-1, by omega⟩⟩

theorem witness_of_factor (hab : a.Coprime b) (hc : a+b=c)
    (hp : p.Prime) (hP : P p) (hd : p ∣ a*b*c) :
    Witness (lattice P a b c) ((a*b*c : ℕ):ℤ) p := by
  obtain ⟨hl,hr⟩ := two_rows (a:=a) (b:=b) (c:=c) hp hP
  rcases hp.dvd_mul.mp hd with h|h
  · obtain ⟨k,hk,hnd⟩ := row_unit hp hab h (Or.inl (relation hc).1)
    exact ⟨_,hl,k,by push_cast; exact hk,hnd⟩
  · have hac : a.Coprime c := hc ▸ Nat.coprime_self_add_right.mpr hab
    obtain ⟨k,hk,hnd⟩ := row_unit hp hac (dvd_mul_of_dvd_right h a) (Or.inr (relation hc).2)
    exact ⟨_,hr,k,by push_cast; rw [hk]; ring,hnd⟩

/-- The explicitly constructed lower endpoint belongs to the span. -/
theorem least_mem (hbase : P 2 ∨ P 3) (hab : a.Coprime b) (hc : a+b=c) :
    (least P (a*b*c) : ℤ) ∈ lattice P a b c := by
  have ht := congrArg Nat.cast (cost_mul_least P (a*b*c)) (α := ℕ) (β := ℤ)
  rw [Nat.cast_mul] at ht
  apply peel (s:=support P (a*b*c)) _ ht.symm (base_mem hbase hab hc)
  · intro p hp
    obtain ⟨hm,hP⟩ := Finset.mem_filter.mp hp
    exact witness_of_factor hab hc (Nat.prime_of_mem_primeFactors hm) hP
      (Nat.dvd_of_mem_primeFactors hm)
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem divided_row {w : ℤ} {t : ℕ} (ht : t ≠ 0)
    (hp : p.Prime) (hP : P p) (hw : (t:ℤ) ∣ (p:ℤ)*w) : (least P t : ℤ) ∣ w := by
  rw [Int.natCast_dvd] at hw ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hw
  by_cases hd : p ∣ t
  · have hpc : p ∣ cost P t :=
      Finset.dvd_prod_of_mem (fun q => q)
        (show p ∈ support P t from Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,ht⟩,hP⟩)
    have hh : p*least P t ∣ p*w.natAbs :=
      (Nat.mul_dvd_mul hpc (dvd_refl (least P t))).trans (by rw [cost_mul_least]; exact hw)
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hh
  · have hlt : least P t ∣ t := ⟨cost P t, by rw [mul_comm, cost_mul_least]⟩
    have hcop := (hp.coprime_iff_not_dvd.mpr hd).symm.coprime_dvd_left hlt
    exact hcop.dvd_of_dvd_mul_left (hlt.trans hw)

theorem span_le (ht : a*b*c ≠ 0) (hc : a+b=c) :
    lattice P a b c ≤ Ideal.span {(least P (a*b*c) : ℤ)} := by
  apply Ideal.span_le.mpr
  rintro w ⟨p,hp,hP,rfl|rfl⟩
  · obtain ⟨k,hk,_⟩ := row_factor hp (Or.inl (relation hc).1)
    exact Ideal.mem_span_singleton.mpr (divided_row ht hp hP ⟨k,by push_cast; exact hk⟩)
  · obtain ⟨k,hk,_⟩ := row_factor hp (Or.inr (relation hc).2)
    exact Ideal.mem_span_singleton.mpr (divided_row ht hp hP ⟨k,by push_cast; rw [hk]; ring⟩)

/-- Exact ideal for any allowed primes containing 2 or 3, even an infinite set. -/
theorem exact_span (hbase : P 2 ∨ P 3) (ht : a*b*c ≠ 0) (hab : a.Coprime b) (hc : a+b=c) :
    lattice P a b c = Ideal.span {(least P (a*b*c) : ℤ)} := by
  refine le_antisymm (span_le ht hc) (Ideal.span_le.mpr ?_)
  rintro w (rfl : w = _)
  exact least_mem hbase hab hc

#print axioms cost_dvd
#print axioms cost_mul_least
#print axioms two_rows
#print axioms base_three
#print axioms base_two
#print axioms base_mem
#print axioms relation
#print axioms witness_of_factor
#print axioms least_mem
#print axioms divided_row
#print axioms span_le
#print axioms exact_span
end Tier0.FermatRows
