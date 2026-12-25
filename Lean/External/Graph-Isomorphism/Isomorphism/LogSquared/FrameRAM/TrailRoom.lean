module

public import Isomorphism.LogSquared.FrameRAM.TrailLift

@[expose] public section

/-! # Reusing the root intersection algorithm at any depth -/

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
open Coupling GI.LogSquared.Wide.Wire.CoordinatePlay
variable {r a : Node} (j : Trail r a) (L : Ledger r) (p : a.Model)

def room : Model.Room p where
  host := L.room.host.comap j.pad
  contains g := by
    obtain ⟨x,h⟩ := j.covered g
    change j.pad (a.v.q.incl g) ∈ L.room.host
    rw [← h,j.round]
    exact L.room.closed _ _ (L.room.contains x)
  closed C g h := by
    change j.pad (Model.clip (v := a) C g) ∈ L.room.host
    rw [j.clip]
    exact L.room.closed _ _ h
  solve u hu sub := L.room.solve (j.pad.comp u) (j.injective.comp hu) sub

theorem rename {T : α → Type} [∀ i, Group (T i)] {n m : α → ℕ}
    {U : ∀ i, T i →* Perm (n i)} {V : ∀ i, T i →* Perm (m i)}
    {F : ∀ i, ∀ q : Pair (T i), q.Reply}
    (h : PrefixRead.Service Γ U F) (e : m = n) (he : ∀ i g, HEq (V i g) (U i g)) :
    PrefixRead.Service Γ V F := by
  subst m
  have f : V = U := funext fun i => MonoidHom.ext fun g => eq_of_heq (he i g)
  exact f.symm ▸ h

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

variable {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
include ok

theorem meets : Model.Ready Γ (a := a) (p := p) (fun i => (j i).room (L i) (p i)) := by
  intro β Δ e inc J _ v hv sub
  have t := u.ready inc (J := J) (fun i => (j (e i)).pad.comp (v i))
    (fun i => (j (e i)).injective.comp (hv i)) sub
  exact rename t (funext fun i => (j (e i)).degree) (fun i g => ok (e i) (v i g))
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
