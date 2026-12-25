module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Layers.Traverse
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Wide

@[expose] public section

/-!
# The visible next-event formula

An input belongs to the domain when its complete transcript comes
from the structural program at a valid frame. The formula receives
neither this certificate nor the transcript. Its only history input
is the framed list of replies already obtained.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

theorem Scene.read {α : Type} {Γ : Formula.Context α} {x : α → Input}
    (hd : Num Γ (fun i => (x i).d))
    (hs : Num Γ (fun i => (Scales.mk (x i).d).W))
    (hw : Num Γ (fun i => Timing.work (x i).d))
    (hv : Word Γ (fun i => (x i).visible)) :
    Scene Γ x := by
  obtain ⟨hm,hf⟩ := Labels.readNat
    (n := fun i => (x i).m) (x := fun i => visiblePacket (x i).F) hv
  obtain ⟨ht,hp⟩ := Fields.split (w := fun i => topData (x i).F)
    (tail := fun i => packet (x i).F) hf
  exact ⟨⟨hd,hm,hp⟩,TopData.read (F := fun i => (x i).F) ht,hs,hw⟩

variable {k b : ℕ} (A : Affine.Solver k) (ha : Affine.Priced A b) (P : Input → Prop)

structure Playback where
  x : Input
  fee : ℕ
  f : x.F.Services x.ht x.hd k
  ready : Ready P x
  good : x.accurate A ha fee f

def Playback.source {A : Affine.Solver k} {ha : Affine.Priced A b} {P : Input → Prop}
    (a : Playback A ha P) : Source where
  d := a.x.d
  hd := a.x.hd
  v := a.x.visible
  answer := a.x.j.encodeReply ((a.x.whole A ha a.fee).run a.f)
  log := ((a.x.whole A ha a.fee).requests a.f).map (a.x.label a.f)

variable {A ha P}

set_option maxHeartbeats 1200000 in
theorem next {ok : Source → Prop} (access : Access P) (replay : Affine.Replay A ha)
    (real : ∀ z, ok z → ∃ a : Playback A ha P, a.source = z) :
    Source.NextWide ok := by
  intro α Γ x pre rem domain split hd hs hw hv saved
  choose a eq using fun i => real (x i) (domain i)
  have scene : Scene Γ (fun i => (a i).x) :=
    Scene.read
      (hd.congr (fun i => congrArg Source.d (eq i).symm))
      (hs.congr (fun i => congrArg (fun u : Source => (Scales.mk u.d).W) (eq i).symm))
      (hw.congr (fun i => congrArg (fun u : Source => Timing.work u.d) (eq i).symm))
      (hv.congr (fun i => congrArg Source.v (eq i).symm))
  have run := traverse access replay scene (fun i => (a i).ready)
    (fun i => (a i).fee) (fun i => (a i).f) (fun i => (a i).good)
  have log := fun i => (split i).trans (congrArg Source.log (eq i).symm)
  exact (run.next pre rem log saved).congr fun i =>
    congrArg (fun u : Source => event u.answer (rem i)) (eq i)

end GI.Quartic.OrdinaryRAM.Regular.Layers
