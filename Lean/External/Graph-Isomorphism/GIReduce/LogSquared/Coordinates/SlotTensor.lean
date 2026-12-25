module

public import GIReduce.LogSquared.Coordinates.TensorIndex
public import GIReduce.LogSquared.Coordinates.SlotPivots
public import GIReduce.LogSquared.Coordinates.SlotProjective

@[expose] public section

/-! # Matrix coordinates of the tensor-square of a tensor-square -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P]

open GI.Vector.Coordinates
abbrev size := finrank N.powerBase.K (C.movingSpace i)
abbrev width := size C i * size C i
abbrev extent := width C i * width C i

abbrev tensorBasis := TensorIndex.square (TensorIndex.square (display C i))

theorem tensorList :
    List.ofFn (tensorBasis C i) = tensorRows C i := by
  rw [tensorBasis,TensorIndex.list,TensorIndex.list]
  rfl

omit [DecidableEq P] in
theorem extent_eq : extent C i = (C.activeDegree i)^4 := by
  rw [extent,width,size,dim]
  ring

variable [Nontrivial N.V] (g : C.slotFix i)

abbrev moved := fourth N.powerBase.K (action C i g)

theorem proportionalFour :
    ∃ c : N.powerBase.Kˣ, ∀ x,
      moved C i g x = (c : N.powerBase.K) • (projectiveFour (C.fixedAction i)).act g x := by
  obtain ⟨u,hu⟩ := proportional C i g
  refine ⟨(u*u)*(u*u),fun x => ?_⟩
  have h : ∀ x, action C i g x = (u : N.powerBase.K) • (C.fixedAction i).act g x := hu
  have hf := LineTable.double_copy (LinearEquiv.refl N.powerBase.K (C.movingSpace i))
    (LinearEquiv.refl _ _) (action C i g) ((C.fixedAction i).act g) u.val h
  have hh := LineTable.double_copy _ _ _ _ _ hf x
  simp only [TensorProduct.congr_refl_refl,LinearEquiv.refl_apply] at hh
  simp only [Units.val_mul]
  exact hh

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
