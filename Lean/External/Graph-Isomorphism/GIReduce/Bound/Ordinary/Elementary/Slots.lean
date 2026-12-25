module

public import GIReduce.Bound.Ordinary.Elementary.Cases
public import GIReduce.Bound.Ordinary.Rows.Image
public import GITheory.Abelian.Types.Kernels
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Local submodules of a possibly correlated elementary section

Intersect each projected factor with the elementary section. These
pieces can overlap, and their sum need not exhaust the section.
Conjugation permutes the pieces, and every factor acts through its
own image modulo the upper denominator on its piece.
-/

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group)

local instance normal : (B.factor U).Normal :=
  ChiefStep.section_normal (B := B.group) (U := U.group)

abbrev Space := Additive (B.factor U)

abbrev action := conjugate (B.factor U) B.cover.project (B.characteristic U)

def piece (i : Fin F.m) : Submodule (ZMod (B.characteristic U)) (Space B U) :=
  AddSubgroup.toZModSubmodule _ (Subgroup.toAddSubgroup
    ((F.imagePart (Frame.lower B hb) i).subgroupOf (B.factor U)))

theorem mem_piece (i : Fin F.m) (x : Space B U) :
    x ∈ piece F B U hb i ↔ x.toMul.val ∈ F.imagePart (Frame.lower B hb) i := Iff.rfl

theorem act (g : j.cover.group) (x : Space B U) :
    ((action B U).act g x).toMul.val =
      (B.cover.project g)⁻¹ * x.toMul.val * B.cover.project g := by
  change (MulAut.conjNormal ((B.cover.project g)⁻¹) x.toMul).val = _
  rw [MulAut.conjNormal_apply,inv_inv]

theorem transport (i : Fin F.m) (g : j.cover.group) :
    (piece F B U hb i).map ((action B U).act g) ≤
      piece F B U hb ((F.slots g)⁻¹ i) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_piece,act]
  have h := F.lower_conjugate B hb g⁻¹ i _ ((mem_piece _ _ _ _ _ _).mp hx)
  erw [map_inv,map_inv,inv_inv] at h
  exact h

theorem moves (i : Fin F.m) (g : j.cover.group) :
    (piece F B U hb i).map ((action B U).act g) =
      piece F B U hb ((F.slots g)⁻¹ i) := by
  refine le_antisymm (transport F B U hb i g) ?_
  intro x hx
  have h := transport F B U hb ((F.slots g)⁻¹ i) g⁻¹ ⟨x,hx,rfl⟩
  rw [map_inv,inv_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h
  exact ⟨_,h,(action B U).vectors.inv_act x g⟩

theorem stable (i : Fin F.m) (g : F.kernel) {x : Space B U}
    (hx : x ∈ piece F B U hb i) : (action B U).act g.val x ∈ piece F B U hb i := by
  have h := transport F B U hb i g.val ⟨x,hx,rfl⟩
  rwa [show F.slots g.val = 1 from F.trivial g.property,inv_one,Equiv.Perm.one_apply] at h

end GI.Faithful.Ordinary.Elementary.Slots
