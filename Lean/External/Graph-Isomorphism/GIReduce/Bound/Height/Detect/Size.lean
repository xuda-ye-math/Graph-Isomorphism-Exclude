module

public import GITheory.Table.Fixed.Alternating.Candidates

@[expose] public section

/-!
# A bounded search for the possible natural degree

The order screen is only a necessary test. Its positive branch gives
a concrete integer for the subsequent group-theoretic tests, without
assuming that factorial order determines a simple group.
-/

namespace GI.Height.Compute.Detect

open Service Tables.Fixed Tables.Fixed.Recognition

def degree? (m k : ℕ) :=
  (List.range (k+1)).find? fun v => decide (5 ≤ v ∧ 2*m = v.factorial)

theorem degree_spec {m k v : ℕ} (h : degree? m k = some v) :
    5 ≤ v ∧ v ≤ k ∧ 2*m = v.factorial := by
  unfold degree? at h
  have ht := List.find?_some h
  have ha := of_decide_eq_true ht
  exact ⟨ha.1,Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h)),ha.2⟩

theorem degree_of_eq {m k v : ℕ} (hv : 5 ≤ v) (hk : v ≤ k) (he : 2*m = v.factorial) :
    degree? m k = some v := by
  cases h : degree? m k with
  | none =>
    have ht := List.find?_eq_none.mp h v (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (ht (decide_eq_true ⟨hv,he⟩)).elim
  | some u =>
    obtain ⟨hu,_,hc⟩ := degree_spec h
    apply congrArg some
    rcases lt_trichotomy u v with hlt|heq|hlt
    · exact (((Nat.factorial_lt (by omega)).mpr hlt).ne (hc.symm.trans he)).elim
    · exact heq
    exact (((Nat.factorial_lt (by omega)).mpr hlt).ne (he.symm.trans hc)).elim

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

omit [DecidableEq X] in
include D in
theorem width {v : ℕ} (he : 2*Nat.card G = v.factorial) :
    v ≤ Fintype.card X + 2 := by
  have h := Nat.card_le_card_of_injective _ D.faithful
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := X)] at h
  by_contra! hn
  have h₁ : (Fintype.card X + 2).factorial < v.factorial :=
    (Nat.factorial_lt (by omega)).mpr hn
  have ht : 2 * (Fintype.card X).factorial ≤ (Fintype.card X + 2).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_succ _))
  omega

include hs in
theorem degree_some {k : ℕ} (h : Model G k) :
    degree? (D.order s) k = some (degree D s hs h).val := by
  obtain ⟨hv,hk,he⟩ := (degree D s hs h).property
  exact degree_of_eq hv hk ((congrArg (2 * ·) (order_eq D s hs)).trans he)

def reject {k n : ℕ} (h : ¬ Model G k) : Candidates G k n where
  data := []
  hits := fun Y a b hv hk e => (h ⟨Y,a,b,hv,hk,⟨e⟩⟩).elim
  bound := Nat.zero_le _

variable [DecidableEq G] [Nontrivial G]

include hs in
theorem affordable {v k : ℕ} (he : degree? (D.order s) k = some v)
    (hl : D.order (maximal D s hs) ≤ limit v) :
    (Numbering.elements s (D.order s)).length ≤ listingBound k (Fintype.card X) := by
  rw [listed_length D s hs]
  have : Finite G := Finite.of_injective _ D.faithful
  obtain ⟨_,hd,hc⟩ := degree_spec he
  have hi := (maximal_spec D s hs).2
  rw [D.order_eq] at hl
  rw [order_eq D s hs] at hc
  apply le_trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hc.le)
  apply listing hd
  apply le_trans hc.ge
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((listGroup (maximal D s hs)).index_mul_card.ge.trans
    (Nat.mul_le_mul hi hl))

end GI.Height.Compute.Detect


