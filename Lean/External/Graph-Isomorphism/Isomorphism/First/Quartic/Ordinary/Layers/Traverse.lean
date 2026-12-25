module

public import Isomorphism.First.Quartic.Ordinary.Layers.Replay
public import Isomorphism.First.Quartic.Ordinary.Layers.Whole
public import Isomorphism.First.Quartic.Ordinary.Layers.Event

@[expose] public section

/-!
# Replay both perfect stages from the actual answers

The direct late call is always reached. A second late call needs a
certificate that its paired request occurs in the early trace. We
obtain that certificate from the secondary continuation of the stage
combinator, so no correctness assumption on unvisited answers is used.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}
    {k b : ℕ} {A : Affine.Solver k} {ha : Affine.Priced A b}
    {P : Input → Prop} (access : Access P) (replay : Affine.Replay A ha)
    (scene : Scene Γ x) (ok : ∀ i, Ready P (x i))
    (fee : α → ℕ) (f : ∀ i, (x i).F.Services (x i).ht (x i).hd k)
    (good : ∀ i, (x i).accurate A ha (fee i) (f i))

include access replay scene ok good

set_option maxHeartbeats 1200000 in
theorem early_secondary :
    Secondary Γ (fun i => (x i).early A ha (fee i) (f i))
      (fun i => ((x i).early A ha (fee i) (f i)).all) := by
  intro β g w z issued packed
  let y := fun i => (x (g i)).twin (w i) (z i)
  have s := access.double (scene.reindex g) (fun i => (ok (g i)).1) y packed
  have h := late_replay access s (fun i => (ok (g i)).2 (y i))
    (fun i => fee (g i)) (fun i => (x (g i)).copies (f (g i)) (y i)) replay
    (fun i => (x (g i)).copy_clean A ha (fee (g i)) (f (g i))
      (w i) (z i) (good (g i)) (issued i))
  exact h.congr
    (fun i => ((x (g i)).copy_trace A ha (fee (g i)) (f (g i)) (w i) (z i)).symm)
    (fun i => ((x (g i)).copy_answer A ha (fee (g i)) (f (g i)) (w i) (z i)).symm)

set_option maxHeartbeats 1200000 in
theorem early_replay :
    PlaysAt Γ (fun i => (x i).early A ha (fee i) (f i))
      (fun i => ((x i).early A ha (fee i) (f i)).all) := by
  let p := fun i => (x i).early A ha (fee i) (f i)
  have h := late_replay access scene (fun i => (ok i).1) fee
    (fun i => (x i).direct (f i)) replay
    (fun i => (x i).direct_clean A ha (fee i) (f i) (good i))
  refine stage (p := p) access.ops scene.data (fun i => (ok i).1) scene.word ?_
    (early_secondary access replay scene ok fee f good)
  exact h.congr (fun i => ((x i).direct_trace A ha (fee i) (f i)).symm)
    (fun i => ((x i).direct_answer A ha (fee i) (f i)).symm)

set_option maxHeartbeats 1200000 in
theorem traverse :
    Plays Γ
      (fun i => (((x i).whole A ha (fee i)).requests (f i)).map ((x i).label (f i)))
      (fun i => (x i).j.encodeReply (((x i).whole A ha (fee i)).run (f i))) := by
  let p := fun i => (x i).early A ha (fee i) (f i)
  have h := early_replay access replay scene ok fee f good
  refine Plays.congr (Plays.finish h
    (v := fun i => (x i).j.encodeReply (readFirst (x i).j ((p i).all.run (p i).service))) ?_)
    (fun i => ((x i).trace_eq A ha (fee i) (f i)).symm)
    (fun i => ((x i).result_eq A ha (fee i) (f i)).symm)
  intro β g w
  exact first (scene.data.reindex g) (fun i => (p (g i)).all.run (p (g i)).service) w

end GI.Quartic.OrdinaryRAM.Regular.Layers
