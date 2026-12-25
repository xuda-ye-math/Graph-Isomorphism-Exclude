module

public import Isomorphism.LogSquared.LocalRAM.MeetingFinal

@[expose] public section

/-! # The two continuations of the rank loop -/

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
variable {o : ℕ} (ord : Simple.ExceptionalOrder.{0} x.d o)

variable (r? : Option (A.Ready B u₀))

abbrev after := Joined.afterSettled main z entry S ord hh A B ha hb U T fee
  (ordinaryCalls N h z) x.hd he a (z := u₀) r?

def ending : Option (A.Ready B u₀) → Answer (A.Product B) → Script → Prop
  | none,b,s => s = [] ∧ b = none
  | some r,b,s =>
    let q := trial (main := main) z U T fee entry S hh A B hb u₀ r ord
    let supply := x.supply P f e
    ∃ t, s = events q supply (Local.outside (encoding N h E).wire supply) ++ t ∧
      terminal (x := x) (main := main) S hh A B hb u₀ r (q.run supply) b t

theorem after_keeps :
    Keeps N h P f e z extra (after N h z U T fee entry he S hh A B ha hb u₀ ord r?) := by
  cases r? with
  | none =>
    intro r hr
    exact False.elim (List.not_mem_nil hr)
  | some r =>
    exact final_keeps N h P f e z U T fee entry he extra S hh A B ha hb u₀ r ord

theorem after_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    Covered N h E P f e z (after N h z U T fee entry he S hh A B ha hb u₀ ord r?)
      (ending N h E P f e z U T fee entry S hh A B hb u₀ ord r?) := by
  cases r? with
  | none =>
    refine ⟨[],?_,rfl,rfl⟩
    exact Local.Reports.local_done _ _
  | some r =>
    exact final_reply N h E P f e z U T fee entry he S hh A B ha hb u₀ r ord hf

end Late

end Job

end GI.LogSquared.Wide.Wire
end
