module

public import Isomorphism.LogSquared.FrameRAM.PlaneOperatorEntry

@[expose] public section

/-! # Read the map forgetting the field structure of an operator -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
open Summand.Assembly.Primary.Operators
open GI.FiniteAlgebra.Dispatch
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable (h : Read Γ d)
include h

theorem Read.inclusion :
    BasisRAM.Map Γ (fun i => (d i).opRows) (fun i => EvaluationRAM.Rectangle.basis (d i).c (d i).c)
      (fun i => (d i).includeMap) := by
  have k := h.base.linear h.base
  refine ⟨h.opShown,k,h.opShown.collect _ _ ?_⟩
  let m := fun i => (d i).width*(d i).width*(d i).e
  let n := fun z : Σ i, Fin (m i) => (d z.1).n
  have b := h.base.liftFin m
  have t : BasisRAM.Map (Γ.bindFin m) (fun z => (d z.1).c) (fun z => (d z.1).c)
      (fun z => (d z.1).includeMap ((d z.1).opRows z.2)) := by
    refine ⟨b,b,b.collect _ _ ?_⟩
    have inc : Inclusion Γ ((Γ.bindFin m).bindFin n) (fun z => z.1.1) :=
      ⟨fun a => some (some a),fun _ _ => rfl⟩
    exact (h.pull inc).opEntry (fun z => z.1.2) ((Num.finIndex Γ m).liftFin n)
      (fun z => (d z.1.1).c z.2) ((b.liftFin n).entry Sigma.snd (Num.finIndex _ n))
  exact t.packed
end Plane

end Node

end GI.LogSquared.FrameRAM
end
