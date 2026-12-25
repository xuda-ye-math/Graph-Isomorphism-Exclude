module

public import Isomorphism.LogSquared.FrameRAM.StackNormal
public import Isomorphism.LogSquared.FrameRAM.StackStorage

@[expose] public section

/-! # All linear operations and the exact normalized endpoints of a stacked recursive node -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

namespace Call
variable {a : α → Call}

attribute [local instance] Node.restrict Node.tower
variable (h : View Γ a)
include h

theorem View.data : Node.Data Γ (fun i => (a i).node) := by
  refine ⟨h.field,h.rank.mul h.copies,h.rank.mul h.rank,h.degree,h.seeds,
    h.frames.1.congr fun i => stored (a i) _,h.frames.2.congr fun i => stored (a i) _,?_,?_⟩
  · intro β Δ u inc g x hg hx
    have w : Word Δ (fun i => (a (u i)).encode (x i)) :=
      hx.congr fun i => (stored (a (u i)) (x i)).symm
    have v := Stacks.move (h.field.weaken inc) (h.copies.weaken inc) (h.rank.weaken inc)
      (fun i => (Ordinary.normalize (a (u i)).ρ).act (g i)) (h.normal inc g hg) x w
    exact v.congr fun i => stored (a (u i)) _
  · intro β Δ u inc j x hj hx
    have w : Word Δ (fun i => (a (u i)).encode (x i)) :=
      hx.congr fun i => (stored (a (u i)) (x i)).symm
    have v := applyUnit (h.field.weaken inc) (h.copies.weaken inc) (h.rank.weaken inc) x w j hj
    exact v.congr fun i => stored (a (u i)) _

end Call
end Stacks

end GI.LogSquared.FrameRAM
end
