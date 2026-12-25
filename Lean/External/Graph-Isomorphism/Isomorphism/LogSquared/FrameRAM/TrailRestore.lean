module

public import Isomorphism.LogSquared.FrameRAM.TrailCuts
public import Isomorphism.LogSquared.FrameRAM.TrailBook
public import Isomorphism.LogSquared.FrameRAM.TrailRoom
public import Isomorphism.LogSquared.FrameRAM.TrailEntry

@[expose] public section

/-! # Reconstructing a ledger from a root ledger and a single stored question -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a : Node} (j : Trail r a) (L : Ledger r) (p : a.Model)

def restrictLedger : Ledger a where
  order := j.rows L
  nd := (j.slots L).unique
  ys := j.pointsList L
  model := p
  room := j.room L p
  D := j.book L

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

variable {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
include ok

theorem restricted (d : Data Γ a) :
    Base Γ (fun i => (j i).restrictLedger (L i) (p i)) := by
  refine ⟨⟨d,u.weights ok,?_,?_⟩,u.passive ok,u.cutsLocal ok,u.meets ok,u.directory ok⟩
  · exact u.entry.cutoff.congr fun i => congrArg Limits.M (j i).limits.symm
  exact u.entry.cap.congr fun i => congrArg (fun b : Limits => 2^b.M) (j i).limits.symm

theorem restored (h : Packet.Read Γ a) (z : ∀ i, 0 < (a i).B.n) :
    Base Γ (r := fun i => Packet.replace (a i) (z i))
      (fun i => ((j i).replay (z i)).restrictLedger (L i) (playback (p i) (z i))) := by
  have v : Indexed Γ (a := fun i => Packet.replace (a i) (z i)) L
      (fun i => (j i).replay (z i)) := ⟨u.toBase,u.mask⟩
  have d := h.data (u.entry.field.prime.congr fun i => (j i).prime.symm)
    (u.entry.degree.congr fun i => (j i).degree.symm) z
  exact v.restricted (p := fun i => playback (p i) (z i)) (fun i => ok i) d
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
