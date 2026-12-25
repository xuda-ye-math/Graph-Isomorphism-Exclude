module

public import GITheory.Position.Batches.Family

@[expose] public section

/-!
# Small perfect subgroups of a relaxed answer

A batch containing the support can be chosen independently for each
perfect subgroup. Restrict its positions to the batch and invoke the
separation theorem there. Only membership of gz and z in the relaxed
set is used. In particular there is no assumed source-to-source table.
-/

namespace GI.Position.Batches.Family

open Module WreathAction

universe u v

variable {F V C L S : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group S]
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]
  {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
  (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H) (p : S →* L) (z : L)

def positionMap (w : H →* Wreath G X) (η : L →* H) (p : S →* L) : S →* Wreath G X :=
  w.comp (η.comp p)

omit [DecidableEq X] in
theorem outside {K : Subgroup S} {i : X}
    (hi : i ∉ (slots (positionMap w η p)).support K) (g : K) :
    (w (η (p g.val))).outer i = i ∧ (w (η (p g.val))).base i = 1 := by
  by_contra hn
  exact hi ((support_iff _).mpr ⟨g.val,g.property,not_and_or.mp hn⟩)

variable [Finite H] [Finite F] [FiniteDimensional F V] [FiniteDimensional F C]

theorem source_correction_for (base : A.scheme = .full → DoubleTest.{u,v}) (hw : Function.Injective w)
    (hr : RightSet p.range z ⊆ A.relaxed x y E η) (K : Subgroup S) [Group.IsPerfect K]
    (hn : (slots (positionMap w η p)).support K ≠ ∅)
    (ht : ((slots (positionMap w η p)).support K).card ≤ t) :
    ∀ g ∈ K, ∃ c : Cˣ, D.move (η (p g)) c x = x := by
  let I := (slots (positionMap w η p)).support K
  have hi : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨B,hB,hIB⟩ := A.covers I hi ht
  let J : Finset B := I.subtype (· ∈ B)
  have hj : J.Nonempty := by
    obtain ⟨i,hi⟩ := hi
    exact ⟨⟨i,hIB hi⟩,Finset.mem_subtype.mpr hi⟩
  have hlen : J.card ≤ t := by
    rw [show J = I.subtype (· ∈ B) from rfl,Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans ht
  have hmem (g : K) : η (p g.val) ∈ withinBatch w B := by
    apply (within_iff w B _).mpr
    exact fun i h => outside η p (fun hi => h (hIB hi)) g
  let q : K →* withinBatch w B :=
    ((η.comp p).comp K.subtype).codRestrict (withinBatch w B) hmem
  have hs (g : K) (i : B) (h : i ∉ J) :
      (trim w B (q g)).outer i = i ∧ (trim w B (q g)).base i = 1 := by
    have hp := outside η p (w := w) (K := K) (i := i.val)
      (fun hi => h (Finset.mem_subtype.mpr hi)) g
    exact ⟨Subtype.ext hp.1,hp.2⟩
  have hz := hr (mem_rightSet_self _ _)
  have he (g : K) := A.common_cell x y E η (g := p g.val) (z := z)
    (hr ((mul_mem_rightSet _ _ _).mpr ⟨g.val,rfl⟩)) hz hB (hmem g)
  have h := (E B).correct_perfect_for (trim w B) q A.scheme base (trim_injective w B hw) hj hlen hs
    (x := A.source x B) rfl (A.commutes B hB) (he 1).2 (fun g => (he g).1)
  exact fun g hg => h ⟨g,hg⟩

theorem source_correction (base : DoubleTest.{u,v}) (hw : Function.Injective w)
    (hr : RightSet p.range z ⊆ A.relaxed x y E η) (K : Subgroup S) [Group.IsPerfect K]
    (hn : (slots (positionMap w η p)).support K ≠ ∅)
    (ht : ((slots (positionMap w η p)).support K).card ≤ t) :
    ∀ g ∈ K, ∃ c : Cˣ, D.move (η (p g)) c x = x :=
  A.source_correction_for x y E η p z (fun _ => base) hw hr K hn ht

end GI.Position.Batches.Family
