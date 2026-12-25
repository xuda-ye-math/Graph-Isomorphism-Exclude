module

public import GITheory.Position.Batches.Pull
public import GITheory.Position.Batches.Relabel

@[expose] public section

/-!
# Transport of all extra units

The intersection is taken over the actual tests for each batch.
Relabeling preserves nonemptiness, disjointness, the two cardinality
bounds and the number of positions. Hence pulling back along any
corrected span map sends the target extra algebra into the source one.
-/

namespace GI.Position.Batches

open Module WreathAction

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {B B' : Finset X} {D : Context F H V C} {U W : Submodule F V}
  {z : H} {c : Cˣ} {t : ℕ}

namespace Context.Corrections

theorem mem_extra (E : D.Corrections (withinBatch w B) U) {a : RowEnd F U} :
    a ∈ E.extra (trim w B) t ↔
      ∀ L, IsTest (trim w B) t L → a ∈ E.testAlgebra L := by
  constructor
  · exact fun h L hl => E.extra_le _ _ _ hl h
  · intro h
    have ha : Algebra.adjoin F ({a} : Set (RowEnd F U)) ≤ E.extra (trim w B) t :=
      le_iInf₂ fun L hl => Algebra.adjoin_le (Set.singleton_subset_iff.mpr (h L hl))
    exact ha (Algebra.subset_adjoin (Set.mem_singleton _))

theorem pull_extra (E : D.Corrections (withinBatch w B) U)
    (E' : D.Corrections (withinBatch w B') W)
    (hz : (subsets w).act B z = B') (he : U.map (D.move z c).toLinearMap = W)
    {a : RowEnd F W} (ha : a ∈ E'.extra (trim w B') t) :
    pull he a ∈ E.extra (trim w B) t := by
  apply E.mem_extra.mpr
  rintro _ ⟨I,J,hi,ht,hd,hj,rfl⟩
  let f := (relabel hz).toEmbedding
  let L' := locked D w W B' ((I ∪ J).map f)
  have hL : IsTest (trim w B') t L' := by
    refine ⟨I.map f,J.map f,hi.map,by rw [Finset.card_map]; exact ht,
      (Finset.disjoint_map f).mpr hd,?_,?_⟩
    · rw [Finset.card_map, ← Nat.card_congr (relabel hz)]
      exact hj
    · rw [← Finset.map_union]
  exact E.pull_test E' _ L' he (conjugate_locked hz (I ∪ J))
    (E'.extra_le _ _ _ hL ha)

end Context.Corrections

variable {e : V ≃ₗ[F] V} {R : Subalgebra F (RowEnd F U)} {R' : Subalgebra F (RowEnd F W)}
  (he : U.map e.toLinearMap = W) (h : ∀ a ∈ R', pull he a ∈ R)

def pullUnit (a : R'ˣ) : Rˣ :=
  let f := ((pull he).toAlgHom.comp R'.val).codRestrict R (fun b => h _ b.property)
  Units.map f.toMonoidHom a

theorem pullUnit_apply (a : R'ˣ) (x : U) :
    e (((pullUnit he h a).val.val.unop x).val) = (a.val.val.unop (e.ofSubmodules U W he x)).val :=
  pull_intertwine he _ _

end GI.Position.Batches
