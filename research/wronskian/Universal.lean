import Adaptive

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open scoped Classical

/-- Every possible integer input satisfying the single-prime
divisibility condition, with no assumption of a derivative. -/
noncomputable def allRows (P : ℕ → Prop) (t : ℕ) : Ideal ℤ :=
  Ideal.span {w : ℤ | ∃ p : ℕ, p.Prime ∧ P p ∧ (t:ℤ) ∣ (p:ℤ)*w}

theorem dominate {P Q : ℕ → Prop} (hPQ : ∀ p, P p → Q p) (hbase : Q 2 ∨ Q 3)
    {a b c : ℕ} (ht : a*b*c ≠ 0) (hab : a.Coprime b) (hc : a+b=c) :
    allRows P (a*b*c) ≤ lattice Q a b c := by
  rw [exact_span hbase ht hab hc]
  apply Ideal.span_le.mpr
  rintro w ⟨p,hp,hP,hw⟩
  exact Ideal.mem_span_singleton.mpr (divided_row ht hp (hPQ p hP) hw)

theorem maximality {P : ℕ → Prop} (hbase : P 2 ∨ P 3) {a b c : ℕ}
    (ht : a*b*c ≠ 0) (hab : a.Coprime b) (hc : a+b=c) :
    lattice P a b c = allRows P (a*b*c) := by
  refine le_antisymm (Ideal.span_mono ?_) (dominate (fun _ h => h) hbase ht hab hc)
  rintro w ⟨p,hp,hP,rfl|rfl⟩
  · obtain ⟨k,hk,_⟩ := row_factor hp (Or.inl (relation hc).1)
    exact ⟨p,hp,hP,k,by push_cast; exact hk⟩
  · obtain ⟨k,hk,_⟩ := row_factor hp (Or.inr (relation hc).2)
    exact ⟨p,hp,hP,k,by push_cast; rw [hk]; ring⟩

/-- No bounded number of contributing primes can suffice, even if
every possible row satisfying t | p*w is offered for free. -/
theorem universal_obstruction (r : ℕ) {ε : ℝ} (hε : 0≤ε) (he : ε<1) :
    ∃ n : ℕ, 0<n ∧ ∀ K : ℝ, 0<K → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let c := (2^k:ℕ)^n
      let b := c-1
      1<c ∧ ∀ P : ℕ → Prop, (support P (b*c)).card ≤ r →
        ∀ w ∈ allRows P (b*c), w ≠ 0 →
          K * (b:ℝ) * (rad (b*c):ℝ)^ε < (w.natAbs:ℝ) := by
  obtain ⟨n,hn,h⟩ := adaptive_obstruction (r+1) hε he
  refine ⟨n,hn,fun K hK => ?_⟩
  obtain ⟨k₀,hk₀⟩ := h K hK
  refine ⟨k₀,fun k hk => ?_⟩
  let c := (2^k:ℕ)^n
  let b := c-1
  obtain ⟨hc,hu⟩ := hk₀ k hk
  refine ⟨hc,fun P hs w hw hnz => ?_⟩
  let Q := fun p => P p ∨ p=2
  have hb : 0<b := by change 1<c at hc; unfold b; omega
  have ht : 1*b*c ≠ 0 := by
    have : 0<c := lt_trans Nat.zero_lt_one hc
    positivity
  have mem {F : ℕ → Prop} {p t : ℕ} : p ∈ support F t ↔ p ∈ t.primeFactors ∧ F p :=
    Finset.mem_filter
  have hsub : support Q (b*c) ⊆ insert 2 (support P (b*c)) := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem.mp hp
    rcases hp' with hP|heq
    · exact Finset.mem_insert.mpr (Or.inr (mem.mpr ⟨hm,hP⟩))
    · exact Finset.mem_insert.mpr (Or.inl heq)
  have hsize : (support Q (1*b*c)).card ≤ r+1 := by
    rw [one_mul]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs _))
  have hdom : allRows P (1*b*c) ≤ lattice Q 1 b c :=
    dominate (P:=P) (Q:=Q) (fun _ hp => Or.inl hp) (Or.inl (Or.inr rfl)) ht (Nat.coprime_one_left _)
      (by change 1<c at hc; unfold b; omega)
  apply lt_of_not_ge
  intro hle
  exact hu Q hsize ⟨w, hdom (by simpa only [one_mul] using hw), hnz, by
    simpa only [Nat.cast_one,mul_one,one_mul] using hle⟩

#print axioms dominate
#print axioms maximality
#print axioms universal_obstruction
end Tier0.FermatRows
