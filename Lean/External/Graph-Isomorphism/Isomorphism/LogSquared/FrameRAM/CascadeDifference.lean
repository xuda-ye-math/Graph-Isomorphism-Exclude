module

public import Isomorphism.LogSquared.FrameRAM.CascadeDelta
public import Isomorphism.LogSquared.FrameRAM.CascadeAfter

@[expose] public section

/-! # One additional request for a positive-dimensional affine discrepancy -/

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

open Blocks
abbrev Change (Γ : Formula.Context α) (r : α → Root) (b : α → Sheet)
    {p : ∀ i, (b i).node.Model} {x : ∀ i, (b i).Mark} (a : ∀ i, Anchor (x i) (p i))
    (f : α → Policy) (y : ∀ i, Stack.Reply (Bands.Record.labels (M := (a i).layer))) :=
  Yield Γ f (Y := fun i => Stack.Reply (a i).layer.labels)
    (fun i z => Solvable.reply (a i).host.act z.answer)
    (fun i _ l => Bill (r i) (b i) l (deltas (a i) (y i)))

abbrev Diagram (Γ : Formula.Context α) (a : ∀ i, Anchor (x i) (p i)) :=
  Bands.Frame Γ (fun i => (a i).z.d) (fun i => (a i).host)

set_option maxHeartbeats 580000 in
theorem difference (f : α → Policy) (h : Bridge Γ r b p) (v : Diagram Γ a)
    (y : ∀ i, Stack.Reply (Bands.Record.labels (M := (a i).layer)))
    (w : Word Γ (fun i => Solvable.reply (a i).host.act (y i).answer))
    (c : ∀ i, GeneratorCoset (a i).G) (e : ∀ i, (y i).answer = some (c i))
    (pos : ∀ i, 0 < Sections.height (b i).node.Z (Bands.Data.factor (a i).layer)) :
    Change Γ r b a f y := by
  let hc := fun i => Bands.Data.match_of_some (c i) (y i) (e i)
  let u := fun i => (a i).affine (c i) (hc i)
  have word : Word Γ (fun i => Solvable.reply (a i).host.act (some (c i))) :=
    w.congr fun i => congrArg (Solvable.reply (a i).host.act) (e i)
  obtain ⟨s,t⟩ := Solvable.parts (fun i => (a i).host.act) (fun i => some (c i)) v.degree word
  have d := v.affine (c := c) hc t s
  obtain ⟨l,z,k,g⟩ := issueLine (u := u) (b := b) (x := x) (p := p)
    (fun i => (a i).linearDescent (c i) (hc i))
    (fun i => (a i).linear_child (c i) (hc i)) f h d.data
  let W := fun i => (u i).node.output (z i).answer
  let Δ := Γ.adjoin W
  have j : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  have sol : Solved Δ (fun i => (u i).node) :=
    ⟨fun i => (z i).answer,Word.input Δ none,fun i => (z i).sound⟩
  obtain ⟨out,hw⟩ := (v.pull j).deliver (c := c) hc (t.weaken j) sol
  refine ⟨l,out,after k hw,?_⟩
  intro i
  rw [oneDelta (a i) (y i) (c i) (e i) (pos i)]
  exact g i
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
