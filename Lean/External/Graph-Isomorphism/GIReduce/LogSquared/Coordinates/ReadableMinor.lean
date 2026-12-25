module

public import GIReduce.LogSquared.Coordinates.StationaryMinor
public import GIReduce.LogSquared.Coordinates.SlotTensor

@[expose] public section

/-! # Minor tests in the recovered basis for the actual implemented lift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.Vector.Coordinates.SlotOrbit
variable (a : C.activeSlots) (f : refineSlot C a = true) (g : C.slotFix a)
    (i j : Fin (selectedLines C a c main f).val.length)

abbrev testVector (x : Fin ((C.activeDegree a)^4)) :=
  SlotFrame.tensorBasis C a (x.cast (SlotFrame.extent_eq C a).symm)

omit [Nontrivial N.V] in
theorem testVector_eq (x : Fin ((C.activeDegree a)^4)) :
    trialVector C a x = testVector C a x := by
  have h := congrArg (fun l => l[x.val]?) (SlotFrame.tensorList C a)
  have h₁ : x.val < SlotFrame.extent C a := by rw [SlotFrame.extent_eq]; exact x.isLt
  have h₂ : x.val < (SlotFrame.tensorRows C a).length := by rw [SlotFrame.length]; exact x.isLt
  rw [List.getElem?_ofFn,List.getElem?_eq_getElem h₂,dite_eq_left h₁] at h
  exact (Option.some.inj h).symm

private theorem cancel {K : Type} [Field K] (c : Kˣ) (r s t u : K) :
    r * ((c : K) • u) = s * ((c : K) • t) ↔ r*u = s*t := by
  simp only [smul_eq_mul]
  rw [mul_left_comm r,mul_left_comm s,mul_right_inj' c.ne_zero]

private theorem rescale {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    {e w : U ≃ₗ[K] U} {z : Kˣ} (hz : ∀ x, e x = (z : K) • w x)
    (u v : Dual K U) {x y x' y' : U} (hx : x' = x) (hy : y' = y) :
    u x * v (e y) = u y * v (e x) ↔ u x' * v (w y') = u y' * v (w x') := by
  subst x' y'
  rw [hz,hz,map_smul,map_smul]
  exact cancel z _ _ _ _

set_option maxHeartbeats 1000000 in
theorem readableMinor (x y : Fin ((C.activeDegree a)^4)) :
    let v := testVector C a
    let e := SlotFrame.moved C a g
    let u := trialForm C c main a f i
    let w := trialForm C c main a f j
    u (v x) * w (e (v y)) = u (v y) * w (e (v x)) ↔ minorAt C c main a f g i j x y := by
  obtain ⟨z,hz⟩ := SlotFrame.proportionalFour C a g
  exact rescale hz (trialForm C c main a f i) (trialForm C c main a f j)
    (testVector_eq C a x) (testVector_eq C a y)

end Physical

end GI.LogSquared.Coordinates.Native
end
