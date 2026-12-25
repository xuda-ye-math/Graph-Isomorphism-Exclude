module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossPrice
public import Isomorphism.LogSquared.FrameRAM.CascadeDualCoverSolve

@[expose] public section

/-! # A complete gate sweep uses the prescribed level budget -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed
variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h
variable {g : α → Control} {f : α → Policy}

theorem cover (hr : ∀ i, (z i).r = (g i).x.r) (hw : ∀ i, (z i).W = (g i).x.W)
    (hp : ∀ i, (z i).b.bitCost = (g i).x.passive)
    (call : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ t : ∀ i, (z (e i)).v.H, Scan.Table Δ (fun i => (z (e i)).v.act (t i)) →
      Response Δ (g ∘ e) (fun i => (z (e i)).width) (f ∘ e) (fun i => (z (e i)).per)
        (fun i => (z (e i)).action)
        (fun i => Response.shifted (z (e i)).group (z (e i)).v.solutions (t i))) :
    Settled Γ g (fun i => (z i).v) f := by
  have cov (i) : Covers (z i).group (d i).reps :=
    Eq.mp (congrArg (fun K => Covers K (d i).reps) (d i).equal) (d i).cover
  have cl (v : Node) : TernaryClosed v.solutions :=
    Stack.closed _ v.B.coeff v.v.q.task.commutes _ _
  have a := Response.cover (G := fun i => (z i).v.H) (n := fun i => (z i).v.degree)
    (c := g) (w := fun i => (z i).width) (f := f) (m := fun i => (z i).per)
    (A := fun i => (z i).v.solutions) (fun i => (z i).v.act) (fun i => (z i).group)
    (fun i => (d i).reps) (fun i => (z i).v.faithful) h.entry.degree h.reps cov
    (fun i => cl (z i).v) call
  obtain ⟨s,y,b,v⟩ := a
  exact ⟨s,fun i => (y i).val,b,fun i =>
    (z i).charge (hr i) (hw i) (hp i) ((v i).mono ((z i).all_bound (d i)))
      (y i).val (y i).property⟩

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
