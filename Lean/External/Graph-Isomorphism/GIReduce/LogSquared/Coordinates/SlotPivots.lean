module

public import GIReduce.LogSquared.Coordinates.SlotLift
public import GIReduce.LogSquared.Coordinates.Pivots
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

/-! # Use the same recovered frame for the primal and dual inputs and fourth-power tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

def vectors := List.ofFn (display C i)
def forms := List.ofFn (display C i).dualBasis

theorem spanning {K X : Type} [Field K] [AddCommGroup X] [Module K X] {n : ℕ}
    (b : Basis (Fin n) K X) : Spans K (List.ofFn b) := by
  have he : {x | x ∈ List.ofFn b} = Set.range b := by ext; simp [List.mem_ofFn]
  rw [Spans,he]
  exact b.span_eq

theorem primal : Spans N.powerBase.K (vectors C i) := spanning (display C i)
theorem dual : Spans N.powerBase.K (forms C i) := spanning (display C i).dualBasis

def tensorRows := products N.powerBase.K (products N.powerBase.K (vectors C i))

theorem complete : Spans N.powerBase.K (tensorRows C i) :=
  products_span (products_span (primal C i))

theorem length : (tensorRows C i).length = (C.activeDegree i)^4 := by
  rw [tensorRows,products_length,products_length,vectors,List.length_ofFn,dim,← pow_mul]

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
