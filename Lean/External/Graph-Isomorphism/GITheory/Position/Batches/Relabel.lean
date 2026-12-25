module

public import GITheory.Position.Batches.Positions
public import GITheory.Position.Batches.Tests

@[expose] public section

/-!
# Relabeling the point tests of a batch

Moving a batch gives a bijection of its position types. Pulling back an
element supported in the new batch preserves support in the old one.
Every trivial-fixation condition pulls back, including the local map
condition at each marked position.
-/

namespace GI.Position.Batches

open WreathAction

universe v

variable {H : Type*} [Group H] {G X : Type v} [Group G] {w : H →* Wreath G X}
  {B B' : Finset X} {z : H} (hz : (subsets w).act B z = B')

def relabel : B ≃ B' where
  toFun i := ⟨(w z).outer⁻¹ i.val,by
    rw [← hz,subsets_mem,Equiv.Perm.inv_def,Equiv.apply_symm_apply]
    exact i.property⟩
  invFun j := ⟨(w z).outer j.val,(subsets_mem w B z _).mp (hz.ge j.property)⟩
  left_inv i := Subtype.ext ((w z).outer.apply_symm_apply _)
  right_inv j := Subtype.ext ((w z).outer.symm_apply_apply _)

theorem conjugate_idle {g : H} {i : X} (hi : g ∈ idle w ((w z).outer⁻¹ i)) :
    z*g*z⁻¹ ∈ idle w i := by
  have h : z*g*z⁻¹ ∈ idle w ((w z).outer ((w z).outer⁻¹ i)) :=
    (slots w).carry z g _ hi
  rwa [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h

include hz in
theorem conjugate_within {g : H} (hg : g ∈ withinBatch w B') :
    z*g*z⁻¹ ∈ withinBatch w B := by
  intro i hi
  apply conjugate_idle
  apply hg
  rw [← hz,subsets_mem,Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  exact hi

variable {F V C : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U W : Submodule F V}

abbrev locked (D : Context F H V C) (w : H →* Wreath G X) (U : Submodule F V)
    (B : Finset X) (I : Finset B) :=
  (slots (D.batchMap U (trim w B))).lock I

theorem locked_iff {g : D.batchGroup (withinBatch w B) U} {I : Finset B} :
    g ∈ locked D w U B I ↔ ∀ i ∈ I, g.val ∈ idle w i.val := by
  rw [locked,lock_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [idle_iff]
  exact and_congr_left' ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem conjugate_locked (I : Finset B) (g : D.batchGroup (withinBatch w B') W)
    (hg : g ∈ locked D w W B' (I.map (relabel hz).toEmbedding)) :
    z*g.val*z⁻¹ ∈ withinBatch w B ∧
    ∀ h : z*g.val*z⁻¹ ∈ D.batchGroup (withinBatch w B) U,
      ⟨z*g.val*z⁻¹,h⟩ ∈ locked D w U B I := by
  refine ⟨conjugate_within hz g.property.1,fun h => locked_iff.mpr fun i hi => ?_⟩
  exact conjugate_idle (locked_iff.mp hg (relabel hz i)
    (Finset.mem_map.mpr ⟨i,hi,rfl⟩))

end GI.Position.Batches
