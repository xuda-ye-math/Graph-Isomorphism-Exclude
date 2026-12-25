module

public import Isomorphism.LogSquared.LocalRAM.PrefixSupport

@[expose] public section

/-! # Prepending the exact dialogue of the common trial -/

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

abbrev trial (main : GI.CFSG) := (Joined.check main z entry U T fee _
  (Joined.common main z entry S ord hh B hb r₀.packet.C r₀.first r₀.second)).body

abbrev final := Joined.finalCall main z entry S ord hh A B ha hb U T fee
  (ordinaryCalls N h z) x.hd he a r₀

theorem final_keeps :
    Keeps N h P f e z extra (final N h z U T fee entry he S hh A B ha hb u₀ r₀ ord) := by
  exact tail_keeps N h P f e z U fee entry he extra S hh A B ha hb u₀ r₀
    ((trial (main := main) z U T fee entry S hh A B hb u₀ r₀ ord).run (x.supply P f e))

theorem final_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    let q := trial (main := main) z U T fee entry S hh A B hb u₀ r₀ ord
    let supply := x.supply P f e
    Covered N h E P f e z (final N h z U T fee entry he S hh A B ha hb u₀ r₀ ord)
      (fun b s => ∃ t, s = events q supply (Local.outside (encoding N h E).wire supply) ++ t ∧
        terminal (x := x) (main := main) S hh A B hb u₀ r₀ (q.run supply) b t) := by
  dsimp only [final,Joined.finalCall]
  apply Local.Supports.charge
  apply Local.Supports.prefix
  exact tail_reply N h E P f e z U fee entry he S hh A B ha hb u₀ r₀ _ hf

end Late

end Job

end GI.LogSquared.Wide.Wire
end
