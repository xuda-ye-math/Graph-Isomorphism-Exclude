module

public import GITheory.Table.Fixed.Alternating.Cutoff
public import GITheory.Table.Fixed.Coordinates.Numbering
public import GITheory.Group.Simple.Alternating.Transport

@[expose] public section

/-!
# The degree of an unknown natural model

The order determines the natural degree beyond two letters. Recover
that degree by a bounded search. The existence of the model enters only
in proofs, including the proof of the stopping criterion.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service

def Model (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
    5 ≤ Fintype.card Y ∧ Fintype.card Y ≤ k ∧ Nonempty (G ≃* alternatingGroup Y)

variable {G X Y : Type} [Group G] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {k : ℕ}

theorem model_card (hv : 5 ≤ Fintype.card Y) (e : G ≃* alternatingGroup Y) :
    2 * Nat.card G = (Fintype.card Y).factorial := by
  have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Nat.card_congr e.toEquiv,two_mul_nat_card_alternatingGroup,Nat.card_perm,
    Nat.card_eq_fintype_card]

variable (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

include hs in
theorem order_eq : D.order s = Nat.card G := by
  rw [D.order_eq,hs,Subgroup.card_top]

theorem Model.nontrivial (h : Model G k) : Nontrivial G := by
  obtain ⟨Z,_,_,hz,_,⟨e⟩⟩ := h
  have := alternatingGroup.isSimpleGroup
    (show 5 ≤ Nat.card Z by rw [Nat.card_eq_fintype_card]; exact hz)
  exact e.toEquiv.nontrivial

def degree (h : Model G k) :
    {v : ℕ // 5 ≤ v ∧ v ≤ k ∧ 2 * Nat.card G = v.factorial} := by
  let p := fun v : ℕ => 5 ≤ v ∧ 2 * D.order s = v.factorial
  have he : ∃ v ∈ List.range (k+1), p v := by
    obtain ⟨Z,_,_,hz,hk,⟨e⟩⟩ := h
    exact ⟨Fintype.card Z,List.mem_range.mpr (Nat.lt_succ_of_le hk),hz,
      by rw [order_eq D s hs]; exact model_card hz e⟩
  let w := pick _ p he
  exact ⟨w.val,w.property.2.1,Nat.le_of_lt_succ (List.mem_range.mp w.property.1),
    by rw [← order_eq D s hs]; exact w.property.2.2⟩

theorem degree_eq (h : Model G k) (hv : 5 ≤ Fintype.card Y)
    (e : G ≃* alternatingGroup Y) : (degree D s hs h).val = Fintype.card Y := by
  obtain ⟨hl,_,hc⟩ := (degree D s hs h).property
  have hc := (model_card hv e).symm.trans hc
  rcases lt_trichotomy (degree D s hs h).val (Fintype.card Y) with ht | ht | ht
  · exact False.elim (((Nat.factorial_lt (by omega)).mpr ht).ne hc.symm)
  · exact ht
  exact False.elim (((Nat.factorial_lt (by omega)).mpr ht).ne hc)

variable [DecidableEq G]

include hs

theorem complete :
    Hits (Numbering.elements s (D.order s)) k := by
  have : Finite G := Finite.of_injective _ D.faithful
  intro Z _ _ hz _ e
  have : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Z
  obtain ⟨g,hg,_,_⟩ := Alternating.separates (by rw [Nat.card_eq_fintype_card]; omega) hxy
  obtain ⟨a,rfl⟩ := e.surjective g
  exact ⟨a,Numbering.complete s _ hs (order_eq D s hs).symm a,hg⟩

theorem listed_length : (Numbering.elements s (D.order s)).length = Nat.card G := by
  have : Finite G := Finite.of_injective _ D.faithful
  let e := Numbering.lookup s _ hs (order_eq D s hs).symm
  exact (Nat.card_fin _).symm.trans (Nat.card_congr e.symm)

theorem affordable (h : Model G k) [Nontrivial G]
    (hl : D.order (maximal D s hs) ≤ limit (degree D s hs h).val) :
    (Numbering.elements s (D.order s)).length ≤ listingBound k (Fintype.card X) := by
  rw [listed_length D s hs]
  have : Finite G := Finite.of_injective _ D.faithful
  obtain ⟨_,hd,hc⟩ := (degree D s hs h).property
  have hi := (maximal_spec D s hs).2
  rw [D.order_eq] at hl
  apply le_trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hc.le)
  apply listing hd
  apply le_trans hc.ge
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((listGroup (maximal D s hs)).index_mul_card.ge.trans
    (Nat.mul_le_mul hi hl))

end GI.Tables.Fixed.Recognition
