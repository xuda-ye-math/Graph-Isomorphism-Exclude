module

public import Isomorphism.First.Quartic.Ordinary.Layers.Late
public import Isomorphism.First.Quartic.Ordinary.Layers.Stage
public import Isomorphism.First.Quartic.Ordinary.Layers.Read

@[expose] public section

/-!
# Replay the late stage on the visible wire

An upper job is a real call carrying the top action and the frame.
The affine computation uses the pairs returned by the stage, including
the particular representatives chosen by that stage on this path.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}
    {k b : ℕ} {A : Affine.Solver k} {ha : Affine.Priced A b}
    {P : Input → Prop} (access : Access P) (scene : Scene Γ x) (ok : ∀ i, P (x i))
    (fee : α → ℕ) (f : ∀ i, (x i).Late k)

include access scene ok

set_option maxHeartbeats 1200000 in
theorem late_perfect :
    PlaysAt Γ (fun i => (x i).late (fee i) (f i))
      (fun i => ((x i).late (fee i) (f i)).all) := by
  let p := fun i => (x i).late (fee i) (f i)
  refine stage (p := p) access.ops scene.data ok scene.word ?_ ?_
  · have h := scene.data.measure.put.append (access.direct scene ok)
    exact Plays.ask ((Word.bit _ false).append ((Word.bit _ false).append h))
      (fun i => (x i).j.encodeReply ((p i).service .upper))
  · intro β g w z _ packed
    let v := fun i => ((x (g i)).stage true).pack (w i) (z i)
    have data := access.paired (scene.reindex g) (fun i => ok (g i)) v packed
    have h := (scene.data.measure.reindex g).put.append data
    exact Plays.ask ((Word.bit _ false).append ((Word.bit _ false).append h))
      (fun i => ((x (g i)).Second true (w i) (z i)).encodeReply
        ((p (g i)).service (.paired (w i) (z i))))

variable (replay : Affine.Replay A ha)
    (clean : ∀ i, (x i).Clean A ha (fee i) (f i))

include replay clean

set_option maxHeartbeats 1200000 in
theorem late_suffix
    (pairs : Word Γ (fun i => (x i).answer ((x i).pairs (fee i) (f i)))) :
    Plays Γ
      (fun i => (((x i).series A ha (fee i) (f i)).requests ((x i).suffix (f i))).map
        (Affine.request (x i) ((x i).suffix (f i))))
      (fun i => (x i).lateResult A ha (fee i) (f i)) := by
  have lower := access.lower scene ok
  have run := Affine.toStage replay scene.data scene.scale scene.work scene.top
    lower (access.leftover scene ok) (fun i => (x i).pairs (fee i) (f i)) pairs
    (fun i => (x i).correct A ha (fee i) (f i) (clean i))
    (fun i => (x i).short (fee i) (f i))
    (fun i => (x i).suffix (f i))
    (fun i => (x i).ready A ha (fee i) (f i) (clean i))
  refine Plays.finish run ?_
  intro β g result
  apply (upper (scene.data.reindex g) (fun i => (x (g i)).F.partSlice (some false))
    (lower.reindex g) (fun i => ((x (g i)).series A ha (fee (g i)) (f (g i))).run
      ((x (g i)).suffix (f (g i)))) result).congr
  exact fun i => ((x (g i)).answer_eq A ha (fee (g i)) (f (g i))).symm

set_option maxHeartbeats 1200000 in
theorem late_replay :
    Plays Γ (fun i => (x i).lateScript A ha (fee i) (f i))
      (fun i => (x i).lateResult A ha (fee i) (f i)) := by
  let rest := fun i => (((x i).series A ha (fee i) (f i)).requests ((x i).suffix (f i))).map
    (Affine.request (x i) ((x i).suffix (f i)))
  have run := late_perfect access scene ok fee f
  refine Plays.congr (Plays.bind run (r := rest)
    (v := fun i => (x i).lateResult A ha (fee i) (f i)) ?_)
    (fun i => ((x i).split A ha (fee i) (f i)).symm) (fun _ => rfl)
  intro β g pairs
  exact late_suffix access (scene.reindex g) (fun i => ok (g i))
    (fun i => fee (g i)) (fun i => f (g i)) replay (fun i => clean (g i)) pairs

end GI.Quartic.OrdinaryRAM.Regular.Layers
