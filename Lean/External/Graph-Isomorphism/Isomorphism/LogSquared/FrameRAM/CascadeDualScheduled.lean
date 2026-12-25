module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualFormats

@[expose] public section

/-! # Uniform traversal of variable pages with two self-identifying chart formats -/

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

open DualAxis FrameTree FrameTree.Levels
namespace Dual
variable {F : α → Page → Prop} {M : α → ℕ} {x : α → Page}
theorem Formats.route (main : CFSG) (ps : Formats Γ F) (size : ∀ i x, F i x → x.space ≤ M i) :
    Nonempty (Route Γ (fun i => Page.admits (F i)) M) := by
  let V := fun i => Page.admits (F i)
  let e := Slot.i (V := V)
  let Δ := Slot.ports Γ V
  have inc : Inclusion Γ Δ e := ⟨some,fun _ _ => rfl⟩
  obtain ⟨l,y,w,h⟩ := ps.split main size inc
    Slot.ticket Slot.valid (Word.input Δ none) Slot.policy
  exact ⟨⟨l,y,h,w⟩⟩

/-- Only the root needs an external bound. Descendants pay from the same ticket. -/
theorem Formats.run (main : CFSG) (ps : Formats Γ F) (size : ∀ i x, F i x → x.space ≤ M i)
    (room : Num Γ M) (hx : ∀ i, F i (x i)) (hw : Word Γ (fun i => (x i).chart))
    (tag : UniformTag x)
    (alg : Nonunit.Visible Γ (fun i => (x i).root.a.scalarBasis))
    (fits : ∀ i, Packet.Fits (x i).root.N (x i).root.a)
    (ok : ∀ i, (x i).root.Q (x i).root.a.profile) (pos : ∀ i, 0 < (x i).root.a.v.d)
    {n : α → ℕ} (fund : Num Γ n)
    (paid : ∀ i, (x i).rate.price (x i).root.a ≤ n i) :
    Solved Γ (fun i => (x i).root.a) := by
  obtain ⟨b⟩ := ps.route main size
  have u := (ps (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x hx hw tag).1
  obtain ⟨y,hy,h⟩ := b.run room (fun i => (x i).initial)
    (fun i => (x i).initialValid (hx i) (fits i) (ok i) (pos i))
    (initialWord (x := x) u hw alg) fund paid
  change ∀ i, ∃ z : Stack.Reply (x i).root.a.solutions, (x i).root.a.output z.answer = y i at h
  choose z hz using h
  exact ⟨fun i => (z i).answer,hy.congr fun i => (hz i).symm,fun i => (z i).2⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
