module

public import Isomorphism.LogSquared.LocalRAM.RowPreserve

@[expose] public section

/-!
# Isolating the remaining ordinary edges

Only the initial comparison of a late row and the affine subprogram
can have unaccounted children. The four upper paths and all row
restorations preserve the invariant without these hypotheses.
-/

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

variable (extra : N.X.Job → Prop)
    {Y : Type} {ok : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

structure InnerSteps : Prop where
  later : ∀ p, RawRemaining.direct (.layer (.rows p)) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((pending N h z).later p)
  copied : ∀ v' p, RawRemaining.double v' (.layer (.rows p)) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((pending N h z).copied v' p)
  affine : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (.affine q) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((pending N h z).affine q)
  twice : ∀ v' (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v') x.hd),
    RawRemaining.double v' (.affine q) ∈ asked N h P f e z →
    Keeps N h P f e z extra ((pending N h z).twice v' q)

theorem along_inner (hp : FrameTable.Pointwise z.frame) (inner : InnerSteps N h P f e z extra)
    (q : Leg z) (hq : q ∈ asked N h P f e z) :
    Keeps N h P f e z extra (legs N h z q) := by
  unfold legs
  cases q with
  | rows p =>
    dsimp only [Track.Pending.choose]
    apply Keeps.adapt
    exact first_keeps N h P f e z extra p
  | direct q =>
    cases q with
    | affine j =>
      dsimp only [Track.Pending.choose]
      apply Keeps.price
      exact inner.affine j hq
    | layer q =>
      cases q with
      | upper =>
        dsimp only [Track.Pending.choose]
        apply upper_keeps
        exact hp
      | paired p t =>
        dsimp only [Track.Pending.choose]
        apply upper_keeps
        exact Visible.paired_pointwise hp _ _ _
      | rows p =>
        dsimp only [Track.Pending.choose,Track.latePiece]
        apply Keeps.adapt
        apply Keeps.price
        apply recover_keeps
        exact inner.later p hq
  | double v' q =>
    have hv := Visible.original_pointwise hp v'
    cases q with
    | affine j =>
      dsimp only [Track.Pending.choose]
      apply Keeps.price
      exact inner.twice v' j hq
    | layer q =>
      cases q with
      | upper =>
        dsimp only [Track.Pending.choose]
        apply upper_keeps
        exact hv
      | paired p t =>
        dsimp only [Track.Pending.choose]
        apply upper_keeps
        exact Visible.paired_pointwise hv _ _ _
      | rows p =>
        dsimp only [Track.Pending.choose,Track.latePiece]
        apply Keeps.adapt
        apply Keeps.price
        apply recover_keeps
        exact inner.copied v' p hq

theorem frames_of_inner
    (inner : ∀ t : x.OrdinaryAt l, Used N h P f e (.inl t) →
      FrameTable.Pointwise t.frame → InnerSteps N h P f e t extra)
    (aux : AlongExtra N h P f e extra) : Frames N h P f e :=
  frames_of_steps N h P f e extra
    (fun t ht hp => along_inner N h P f e t extra hp (inner t ht hp)) aux

end Job

end GI.LogSquared.Wide.Wire
end
