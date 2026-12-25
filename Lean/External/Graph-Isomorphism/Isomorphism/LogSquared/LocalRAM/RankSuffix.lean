module

public import Isomorphism.LogSquared.LocalRAM.MeetingPrefix

@[expose] public section

/-! # Identifying the exact optional child and its target code -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

namespace Run

variable {r : ℕ} (x : Run r) (l : x.Ready)

abbrev condition :=
  Wire.Job.Late.terminal (x := x.y) (H := x.frame) x.R (x.s.contains x.w)
    x.A x.B (x.s.right_aligned x.w) x.u l x.main

theorem terminal (a : Answer l.packet.C.group) (b : Answer (x.A.Product x.B)) (s : Script)
    (h : x.condition l a b s) :
    x.returns (a.map (fun z => ⟨l,z⟩)) (QuarticJoined.reply x.target b) s := by
  cases a with
  | none =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | some g =>
    obtain ⟨v,hv,rfl⟩ := h
    exact ⟨v,hv,rfl⟩

def suffix : Option x.Ready → Answer (x.A.Product x.B) → Script → Prop
  | none,b,s => s = [] ∧ b = none
  | some t,b,s => ∃ rest, s = x.port.log (x.process t) ++ rest ∧
      x.condition t (x.localValue t) b rest

theorem pending (t : Option x.Ready) (b : Answer (x.A.Product x.B)) (s : Script)
    (h : x.suffix t b s) :
    ∃ rest, s = x.follow t ++ rest ∧
      x.returns (x.accepted t) (QuarticJoined.reply x.target b) rest := by
  cases t with
  | none =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],rfl,rfl,rfl⟩
  | some t =>
    obtain ⟨rest,hs,hv⟩ := h
    exact ⟨rest,hs,x.terminal t (x.localValue t) b rest hv⟩

end Run

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
