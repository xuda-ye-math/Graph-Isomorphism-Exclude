module

public import Isomorphism.LogSquared.FrameRAM.FrameAllowance

@[expose] public section

/-! # Bound all visits of the next tree, including zero-dimensional endpoints -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
theorem Scene.periodBound (d : Scene) :
    (∑ i, d.panel.w i) ≤ 2 * (widthRate * d.src.v.P.widthSum) :=
  period_total d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small

def periodRate (j : ℕ) := 2 * widthRate * roundSize j

theorem Stop.periodBound {W B r j : ℕ} (s : Stop)
    (m : Meter s.w.t W B j r s.root.profile) :
    periods s.child ≤ periodRate j * B := by
  apply s.w.periodBound.trans
  rw [periodRate,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans m.size))

theorem Stop.funded {s : α → Stop} {W B r b : α → ℕ} {j : ℕ}
    (m : ∀ i, Meter (s i).w.t (W i) (B i) j (r i) (s i).root.profile)
    (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i)
    (data : Equipped Γ (fun i => (s i).child)) : Funded Γ (fun i => (s i).child) :=
  fund (j := j+1) (t := fun i => (s i).w.t) (W := W) (r := fun i => nextRadius (r i))
    (periodRate j) (fun i => (s i).afterMeter (m i)) (fun i => (s i).periodBound (m i))
    data lease pay
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
