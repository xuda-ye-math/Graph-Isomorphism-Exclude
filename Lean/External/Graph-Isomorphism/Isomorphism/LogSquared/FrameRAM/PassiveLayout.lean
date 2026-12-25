module

public import Isomorphism.LogSquared.FrameRAM.PassiveExtension

@[expose] public section

/-! # Keep the passive action fixed when the current subgroup and active set shrink -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.LogSquared.Positions
variable {v : Node} {r W u : ℕ}

namespace Profile
variable {s : Profile} {a : s.Record r W u}

structure Layout (a : s.Record r W u) where
  embed : Full (fun i : Supported a.B => (a.B i.val).G) a.Z →* Equiv.Perm s.Y
  faithful : Function.Injective embed
  agrees : ∀ x : s.passive, embed (terminalMap a.action x) = x.val

variable {J : Subgroup (Equiv.Perm s.Y)} (p : Layout a) (h : J ≤ s.passive)

def Layout.thin : Layout (a.thin h) :=
  ⟨p.embed,p.faithful,fun x => p.agrees (Subgroup.inclusion h x)⟩

def Layout.erase (B : Finset s.P.I) : Layout (a.erase B h) :=
  ⟨p.embed,p.faithful,fun x => p.agrees (Subgroup.inclusion h x)⟩

def Located (s : Profile) (r W u : ℕ) := ∃ a : s.Record r W u, Nonempty (Layout a)

variable {t : Profile}

theorem Restricts.located (e : s.Restricts t) (w : s.Located r W u) : t.Located r W u := by
  obtain ⟨a,⟨m⟩⟩ := w
  obtain ⟨L,hL,rfl⟩ := e
  exact ⟨a.thin hL,⟨m.thin hL⟩⟩

theorem Deletes.located (e : s.Deletes t) (w : s.Located r W u) : t.Located r W u := by
  obtain ⟨a,⟨m⟩⟩ := w
  obtain ⟨B,L,hL,rfl⟩ := e
  exact ⟨a.erase B hL,⟨m.erase hL B⟩⟩

end Profile

end Node

end GI.LogSquared.FrameRAM
end
