module

public import Isomorphism.LogSquared.LocalRAM.Postprocess

@[expose] public section

/-! # Exact reply of the common child after its first decoding -/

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

variable (S : H.RowSource) (hh : S.Contains true)
    (C : (S.presented true).Common) (D : C.presented.Cuts)
    (g k : GeneratorCoset C.group) (hp : D.Cheap H.taskPotential)

theorem meeting_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    Covered N h E P f e z (meet N h z U fee entry he S hh C D g k hp)
      (fun out s => ∃ b, Exit.Matches
        (childInput (x := x) (D.frame g k) (D.frame_exact g k)) b s ∧
        out = D.merged g k C.host b) := by
  unfold meet Track.meeting
  apply Local.Supports.finish
  apply Local.Supports.adapt
  exact child_covered N h E P f e z hf (Track.common_child main he entry S hh C D g k hp)

end Late

end Job

end GI.LogSquared.Wide.Wire
end
