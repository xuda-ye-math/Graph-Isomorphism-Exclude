module

public import Isomorphism.LogSquared.FrameRAM.CascadeSlices
public import Isomorphism.LogSquared.FrameRAM.CascadeChange

@[expose] public section

/-! # The entire local layer with a charge for exactly the issued calls -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Sheet
open GI.RAM.Auxiliary.SingleExponential.Double
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} {a : ∀ i, Sheet.Anchor (x i) (p i)}

abbrev sizes (l : List Node) := l.map fun v => v.v.d

theorem layer (f : α → Policy) (h : Bridge Γ r b p) (v : Anchor.Given a Γ)
    (ctx : Anchor.ContextReady Γ x p) (d : Diagram Γ a) :
    Yield Γ f (Y := fun i => RadicalPass.Charge (a i).layer (a i).bound)
      (fun i z => Solvable.reply (a i).host.act z.result.answer)
      (fun i z l => Bill (r i) (b i) l (sizes z.calls)) := by
  obtain ⟨s,y,w,g⟩ := slices (a := a) f h v ctx
  let W := fun i => Solvable.reply (a i).host.act (y i).answer
  let Δ := Γ.adjoin W
  have inc : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  obtain ⟨t,z,k,q⟩ := correction (a := a) f (h.pull inc) (d.pull inc) y (Word.input Δ none)
  refine ⟨fun i => s i ++ t i,fun i => ⟨z i,(a i).z.visits (a i).host (y i),
    ((a i).z.visit_price (a i).host (y i)).1,((a i).z.visit_price (a i).host (y i)).2⟩,
    weaken (bind w k) (fun _ => List.map_append.symm) (fun _ => rfl),?_⟩
  intro i
  dsimp only [sizes,Bands.Record.visits]
  rw [List.map_append]
  exact (g i).append (q i)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
