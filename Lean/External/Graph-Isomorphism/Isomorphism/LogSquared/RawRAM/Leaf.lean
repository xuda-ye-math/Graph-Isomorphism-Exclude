module

public import Isomorphism.LogSquared.RawRAM.Player

@[expose] public section

/-! # Uniform leaf replay with only the caller and the current job visible -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

variable {B : α → Pass.Policy}

/-- The index and the prescribed answer appear in the specification only. -/
structure Call (B : α → Pass.Policy) where
  i : α
  v : Site
  q : Leaf v
  a : q.Reply
  s : Script
  points : q.frame.points = v.e.frame.points
  good : q.Good a
  live : (B i).affine v.x (item v q) a s

namespace Call

variable (c : Call B)

def input := wire c.q.frame c.q.job
def output := reply c.q.frame c.a

end Call

variable {extra : α → Bits}

def Procedure (B : α → Pass.Policy) (extra : α → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (c : β → Call B),
    Data Δ (fun i => (c i).v) (fun i => extra (c i).i) →
    Word Δ (fun i => (c i).input) → Plays Δ (fun i => (c i).s) (fun i => (c i).output)

def rule (B : α → Pass.Policy) (extra : α → Bits) : Rule :=
  fun x y => ∃ (c : Call B) (w : Bits) (b : Bool) (v : Bits), Served c.s w b v ∧
    x = arguments (fields c.v (extra c.i)) c.input w ∧ y = report c.output b v

theorem effective (h : Procedure B extra) : Effective (rule B extra) := by
  intro β Δ x y ok hx
  choose c w b v done left right using ok
  obtain ⟨head,rest⟩ := readPair (hx.congr left)
  obtain ⟨body,hw⟩ := readPair rest
  have out := h c (unpack head) body
  exact (out id done hw).congr fun i => (right i).symm

end GI.LogSquared.Feedback.RawPlay
end
