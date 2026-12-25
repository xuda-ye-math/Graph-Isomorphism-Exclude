module

public import Isomorphism.LogSquared.FrameRAM.CascadeList
public import Isomorphism.LogSquared.FrameRAM.CascadeAt

@[expose] public section

/-! # Solving the constrained stacks before the optional affine correction -/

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

abbrev stacked (a : ∀ i, Sheet.Anchor (x i) (p i)) :=
  fun i => ((a i).z.stackCalls (a i).host).map (fun v => v.v.d)

theorem onList {T : Type} (l : List T) (g : T → ℕ) :
    l.map g = List.ofFn fun i => g (l.get i) := by
  have h := congrArg (List.map g) (List.ofFn_get l).symm
  rw [List.map_ofFn] at h
  exact h

theorem stacked_eq (i : α) :
    stacked a i = List.ofFn fun j => (Anchor.children a ⟨i,j⟩).v.d := by
  dsimp only [stacked,Bands.Record.stackCalls]
  rw [List.map_map]
  exact onList (a i).z.requests (fun q => ((a i).stack q).node.v.d)

set_option maxHeartbeats 580000 in
theorem send (f : α → Policy) (h : Bridge Γ r b p) (v : Anchor.Given a Γ) :
    ∃ (l : α → List Ticket) (z : ∀ i, Stack.Reply (Anchor.children a i).solutions),
      Stage Γ (fun i => dialogue (f i) (l i))
        (batch (Anchor.count a) (fun i => (Anchor.children a i).output (z i).answer)) ∧
        ∀ i, Bill (r i) (b i) (l i) (stacked a i) := by
  let n := Anchor.count a
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have e : Issued (Γ.bindFin n) (r ∘ Sigma.fst) (b ∘ Sigma.fst) (Anchor.children a) (f ∘ Sigma.fst) :=
    issueStack (u := fun t => (a t.1).stack ((a t.1).z.requests.get t.2)) (Γ := Γ.bindFin n) (α := Σ i, Fin (n i)) (r := r ∘ Sigma.fst) (b := b ∘ Sigma.fst) (x := fun t => x t.1) (p := fun t => p t.1)
    (fun t => (a t.1).descent ((a t.1).z.requests.get t.2))
    (fun t => (a t.1).child ((a t.1).z.requests.get t.2))
    (f ∘ Sigma.fst) (h.pull inc) v.toScanData.atEntries
  obtain ⟨l,z,w,g⟩ := batchAsk (n := n) (r := r) (b := b) (f := f) (a := Anchor.children a)
    v.toScanData.requests.count e
  exact ⟨l,z,w,fun i => by rw [stacked_eq]; exact g i⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
