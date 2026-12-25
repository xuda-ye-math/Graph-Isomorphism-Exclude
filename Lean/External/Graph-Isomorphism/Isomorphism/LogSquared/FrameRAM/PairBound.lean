module

public import Isomorphism.LogSquared.FrameRAM.PairBills

@[expose] public section

/-! # A uniform bound for the square of the displayed roster -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet

variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group}

def rowBits (z : Limits) := 2*((2*z.r+2)*(4*z.t+Test.familyCap))

theorem roster_width (D : b.node.Book l) :
    (roster (b := b) D).length ≤ 2^((2*b.node.z.r+2)*(4*b.node.z.t+Test.familyCap)) := by
  have _ : ∀ i, Finite (b.node.axes.E i) := b.node.v.P.fields
  have _ : ∀ i, Finite (b.node.axes.V i) := fun i => Module.finite_of_finite (b.node.axes.E i)
  have _ : ∀ i, Finite (b.node.axes.covectors i) := fun i =>
    Module.finite_of_finite (b.node.axes.E i)
  let C : b.node.axes.Catalogue :=
    ⟨D.vec.rows,D.dual.rows,D.vec.all,D.dual.all,D.vec.length.le,D.dual.length.le⟩
  have h := C.letters (r := b.node.z.r) b.node.v.P.width
    (Nat.le_of_succ_le b.node.v.P.count)
  rw [pow_mul]
  exact (D.bound _ _ _).trans (Nat.pow_le_pow_left h _)

theorem Grid.count (g : Grid D w) : g.bills.length ≤ 2^rowBits b.node.z := by
  rw [rowBits,two_mul,pow_add]
  apply g.length.trans
  rw [pow_two]
  exact Nat.mul_le_mul (roster_width D) (roster_width D)

theorem Grid.charge (g : Grid D w) (c₀ : ℕ) :
    (g.children.map fun n => mass n c₀ (fun i => 2*b.node.v.P.w i)
      (Finset.univ \ b.B)).sum ≤
      2^rowBits b.node.z * (5 * mass b.node.v.d c₀ (fun i => 2*b.node.v.P.w i) Finset.univ) :=
  (g.childMass c₀ _ fun _ => le_rfl).trans (Nat.mul_le_mul_right _ g.count)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
