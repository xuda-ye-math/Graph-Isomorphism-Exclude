module

public import GITheory.LogSquared.Positions.PrimitiveKernel
public import GITheory.Group.Linear.Clifford.Primitive

@[expose] public section

/-!
# Simple constituents of a normal subgroup and their stabilizers
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable (N : Subgroup J) (U : Submodule E V)

def StableFor : Prop := ∀ a ∈ N, ∀ x ∈ U, a.val x ∈ U

structure Constituent : Prop where
  nonzero : U ≠ ⊥
  stable : StableFor N U
  minimal : ∀ W : Submodule E V, W ≤ U → W ≠ ⊥ → StableFor N W → U ≤ W

theorem constituent_below [Finite V] (hs : StableFor N U) (hne : U ≠ ⊥) :
    ∃ W ≤ U, Constituent N W := by
  let s := {W : Submodule E V | W ≤ U ∧ W ≠ ⊥ ∧ StableFor N W}
  obtain ⟨W,⟨hw,hb,hn⟩,hm⟩ := (Set.toFinite s).exists_minimal ⟨U,le_rfl,hne,hs⟩
  exact ⟨W,hw,hb,hn,fun D hd hd' h => hm ⟨hd.trans hw,hd',h⟩ hd⟩

def preserver : Subgroup J where
  carrier := {g | ∀ x, g.val x ∈ U ↔ x ∈ U}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg _).trans (hh x)
  inv_mem' := by
    intro g hg x
    exact (hg (g.val.symm x)).symm.trans (by rw [LinearEquiv.apply_symm_apply])

theorem stable_le (h : StableFor N U) : N ≤ preserver U := by
  intro a ha x
  refine ⟨fun hx => ?_,h a ha x⟩
  have e : a.val.symm (a.val x) ∈ U := h _ (N.inv_mem ha) _ hx
  rwa [LinearEquiv.symm_apply_apply] at e

def onSpace : preserver (J := J) U →* (U ≃ₗ[E] U) where
  toFun g := {
    toFun x := ⟨_,(g.property x.val).mpr x.property⟩
    invFun x := ⟨_,((g⁻¹).property x.val).mpr x.property⟩
    left_inv x := Subtype.ext (g.val.val.symm_apply_apply x.val)
    right_inv x := Subtype.ext (g.val.val.apply_symm_apply x.val)
    map_add' x y := Subtype.ext (map_add g.val.val x.val y.val)
    map_smul' a x := Subtype.ext (map_smul g.val.val a x.val) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

end Test

end GI.LogSquared.Positions
end

