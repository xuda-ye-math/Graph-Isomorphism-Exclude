module

public import Isomorphism.LogSquared.LocalRAM.MeetingReply

@[expose] public section

/-! # Both terminal cases after the common trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)

variable (z : x.OrdinaryAt l)

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}


open Sweep GI.Faithful.Linked GI.Faithful.Ordinary.Frame.Mixed

namespace Late

variable {size work calls : ℕ}
    (U : Focused.Early.Space x.F c w u size l)
    (T : Focused.TablesAt x.F c w u size work calls) (fee : ℕ)
    (entry : z.frame.Entry H) (ht : H.Exact)
    (pair : GeneratorCoset (v.cover.group × v.cover.group))
    (he : 0 < l) (extra : N.X.Job → Prop)

variable (S : H.RowSource) (hh : S.Contains true) (A B : (S.presented true).Side)
    (ha : S.Aligned true A) (hb : S.Aligned true B)
    (u₀ : Perm (H.markCount true))
    (r₀ : A.Ready B u₀) (out : Answer r₀.packet.C.group)

abbrev tail := Joined.restoreAccepted main z entry S hh A B ha hb U fee
  (ordinaryCalls N h z) x.hd he a r₀ out

theorem tail_keeps : Keeps N h P f e z extra (tail N h z U fee entry he S hh A B ha hb u₀ r₀ out) := by
  cases out with
  | none =>
    intro r hr
    exact False.elim (List.not_mem_nil hr)
  | some g =>
    unfold tail
    dsimp only [Joined.restoreAccepted]
    apply Keeps.finish
    exact preserves N h P f e z U fee entry he extra S hh _ _ g r₀.second _

def terminal (main : GI.CFSG) : Answer r₀.packet.C.group → Answer (A.Product B) → Script → Prop
  | none,b,s => s = [] ∧ b = none
  | some g,b,s =>
    let D := S.commonCuts main.factors main.outer_estimates hh B hb r₀.packet.C
    ∃ v, Exit.Matches (childInput (x := x) (D.frame g r₀.second)
      (D.frame_exact g r₀.second)) v s ∧ b = A.restorePair B r₀.packet.value u₀
        r₀.packet.inside (D.merged g r₀.second r₀.packet.C.host v)

theorem tail_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    Covered N h E P f e z (tail N h z U fee entry he S hh A B ha hb u₀ r₀ out)
      (terminal (x := x) (main := main) S hh A B hb u₀ r₀ out) := by
  cases out with
  | none =>
    refine ⟨[],?_,rfl,rfl⟩
    exact Local.Reports.local_done _ _
  | some g =>
    unfold tail
    dsimp only [Joined.restoreAccepted]
    apply Local.Supports.imp (Local.Supports.finish _ _ _
      (meeting_reply N h E P f e z U fee entry he S hh _ _ g r₀.second _ hf))
    rintro _ s ⟨_,⟨b,hb',rfl⟩,rfl⟩
    exact ⟨b,hb',rfl⟩

end Late

end Job

end GI.LogSquared.Wide.Wire
end
