module

public import GIE.Positions.Combine
public import GIE.Positions.Tensor

@[expose] public section

/-! # A nonzero common eigen-operator without choosing a tensor basis -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open Decompose

abbrev component (i : x.chief.activeSlots) : End x.scalar x.last.child.V :=
  x.chief.refinement.system.f (.inl i) (active x i)

def operator : End x.scalar x.last.child.V :=
  (x.chief.activeRows.map (component x)).prod

theorem realized :
    LinearEquiv.conjAlgEquiv x.scalar x.tensor.e (operator x) =
      PiTensorProduct.map (axes x) := by
  let l := x.chief.activeRows.map (Sum.inl (β := x.chief.otherSlots))
  have nodup : l.Nodup := x.chief.activeRows_spec.nodup.map Sum.inl_injective
  have t := tensor_partial (axes x) l nodup
  refine Eq.trans ?first (t.trans ?second)
  case second =>
    congr 1
    funext i
    rcases i with a | j
    · split
      · rfl
      · rename_i h
        exact (h (List.mem_map.mpr ⟨a,x.chief.activeRows_spec.full a,rfl⟩)).elim
    · simp only [axes,ite_self]
  rw [operator,map_list_prod]
  unfold l
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact x.chief.refinement.system.decomposition_slot (.inl i) (active x i)

theorem carried (v : x.last.child.V) :
    x.tensor.e (operator x v) = PiTensorProduct.map (axes x) (x.tensor.e v) := by
  rw [← realized]
  change _ = x.tensor.e (operator x (x.tensor.e.symm (x.tensor.e v)))
  rw [LinearEquiv.symm_apply_apply]

theorem operator_ne : operator x ≠ 0 := by
  intro h
  apply tensor_ne (axes x) ?_
  · rw [← realized,h,map_zero]
    rfl
  · rintro (i|j)
    · exact active_ne x i
    · have : NeZero (x.otherWidth j) := ⟨x.chief.native_nonzero j.val⟩
      exact (one_ne_zero : (1 : End x.scalar (Fin (x.otherWidth j) → x.scalar)) ≠ 0)

theorem scales (g : x.last.child.G) (h : ∀ i, Restricts x i g) :
    ∃ c : x.scalarˣ, ∀ v, operator x (x.last.child.action.act g v) =
      (c : x.scalar) • operator x v := by
  obtain ⟨a,ha⟩ := x.acts g
  obtain ⟨b,hb⟩ := tensor_scale (axes x) x.tensor.motion g h
  refine ⟨a*b,fun v => x.tensor.e.injective ?_⟩
  erw [carried,map_smul,carried,Units.val_mul,mul_smul]
  change PiTensorProduct.map (axes x) (x.tensor.e (x.last.child.powerBase.representation.act g v)) = _
  erw [ha,map_smul,hb]
  rfl

end GIE.Positions
