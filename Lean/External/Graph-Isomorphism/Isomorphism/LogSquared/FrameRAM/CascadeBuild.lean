module

public import Isomorphism.LogSquared.FrameRAM.CascadeStep

@[expose] public section

/-! # One local circuit for every admissible rank, argument and policy -/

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

variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}

theorem prepare (u : Visible Γ r)
    (h : ∀ i, Fits (r i) (a i) (j i) (p i)) (z : ∀ i, 0 < (a i).B.n)
    (pos : ∀ i, 0 < (a i).v.d) (w : Word Γ (fun i => (j i).wire (r i).L)) :
    Prepared Γ r (fun i => Packet.replace (a i) (z i))
      (fun i => (j i).replay (z i)) (fun i => Trail.playback (p i) (z i)) := by
  obtain ⟨k,t⟩ := Trail.unpack (j := j) u.base w
  refine ⟨u,⟨u.base,k.mask⟩,k.restored (p := p) (fun i => (h i).aligned) t z,
    t.ring (u.base.entry.field.prime.congr fun i => (j i).prime.symm),?_,pos⟩
  intro i
  have b := (h i).bounded
  exact ⟨(h i).aligned,⟨b.floor,b.labels,b.prime,b.height,b.coeff⟩,(h i).ok,(h i).history.replay _⟩

theorem localStep (k : Step) (u : Visible Γ r) (ends : Ends Γ (fun i => (r i).Q)) (t : α → Ticket)
    (v : ∀ i, Valid (r i) (t i)) (w : Word Γ (fun i => (t i).arg)) (f : α → Policy) :
    ∃ (l : α → List Ticket) (y : α → Bits),
      (∀ i, Safe (Valid (r i)) (room (r i)) (t i) (l i) (y i)) ∧
      Stage Γ (fun i => dialogue (f i) (l i)) y := by
  choose a j p h pos e using v
  let z := fun i => Packet.fits_native (a i) (pos i)
  have d := prepare (j := j) (p := p) u h z pos
    (w.congr fun i => congrArg Ticket.arg (e i))
  obtain ⟨l,y,g,good⟩ := k ends d f
  refine ⟨l,y,?_,g⟩
  intro i
  rw [e]
  have b := ((j i).wire_length (r i).L (h i).bounded (pos i) (r i).size)
  have c := replayAnswer (a i) (z i) (good i).1
  exact ⟨b.trans (Nat.le_add_right _ _),output_le (r i) (a i) (j i) c,c,(good i).2⟩

theorem build (k : Step) (u : Visible Γ r) (ends : Ends Γ (fun i => (r i).Q)) :
    Nonempty (Route Γ (fun i => Valid (r i)) (fun i => room (r i))) := by
  let V := fun i => Valid (r i)
  let e := Slot.i (V := V)
  let Δ := Slot.ports Γ V
  have inc : Inclusion Γ Δ e := ⟨some,fun _ _ => rfl⟩
  obtain ⟨l,y,h,w⟩ := localStep k (u.pull inc) (ends.pull inc) Slot.ticket Slot.valid (Word.input Δ none) Slot.policy
  exact ⟨⟨l,y,h,w⟩⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
