module

public import Isomorphism.LogSquared.LocalRAM.Display

@[expose] public section

/-!
# A two-height controller for variable-length services

Take the upper answer first. Restrict both handlers along the actual
continuation, so no answer outside the path is assumed correct.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

variable {p : ∀ i, Route (x i) b} {P : StageInput → Prop}
    (op : Operations P) (hx : Given Γ x) (ok : ∀ i, P (x i))

include op hx ok

theorem respond (a : ∀ i, (x i).j.Reply)
    (ha : Word Γ (fun i => (x i).j.encodeReply (a i)))
    (second : Handlers Γ p (fun i => ((x i).stage b).respond (p i).fee (a i))) :
    Played Γ p (fun i => ((x i).stage b).respond (p i).fee (a i)) := by
  have test := emptyBit (A := fun i => GeneratorCoset (x i).j.cover.group)
    (z := a) (fun i => (x i).j.encodeReply) ha (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β f he
    apply Played.absent (p := fun i => p (f i))
      (q := fun i => ((x (f i)).stage b).respond (p (f i)).fee (a (f i)))
    intro i
    erw [he i]
    rfl
  · intro β f z he
    let w := fun i => ((x (f i)).stage b).slice.correlation (z i)
    let q := fun i => ((x (f i)).stage b).displayStep (p (f i)).fee (w i)
    have hz : Word (Γ.reindex f) (fun i => (x (f i)).j.encodeReply (some (z i))) :=
      (ha.reindex f).congr fun i => congrArg (x (f i)).j.encodeReply (he i)
    have hw := op.correlation (hx.reindex f) (fun i => ok (f i)) b z hz
    have sub : Handlers (Γ.reindex f) (fun i => p (f i)) q :=
      Handlers.restrict (p := p) (q := fun i => ((x i).stage b).respond (p i).fee (a i))
        second f q (by
      intro i j hj
      erw [he i]
      exact hj)
    have out : Played (Γ.reindex f) (fun i => p (f i)) q :=
      display (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) w hw sub
    have eq (i) : Query.charge (p (f i)).fee (q i) =
        ((x (f i)).stage b).respond (p (f i)).fee (a (f i)) := by
      erw [he i]
      rfl
    exact Played.same (q := fun i => .charge (p (f i)).fee (q i)) out eq

theorem stage (first : Plays Γ (fun i => (p i).trace .upper)
      (fun i => (x i).j.encodeReply ((p i).service .upper)))
    (second : Handlers Γ p (fun i => (p i).all)) :
    Played Γ p (fun i => (p i).all) := by
  let a := fun i => (p i).service .upper
  let q := fun i => ((x i).stage b).respond (p i).fee (a i)
  refine Plays.bind first (r := fun i => (p i).calls (q i))
    (v := fun i => (p i).result (q i)) ?_
  intro β f ha
  have sub : Handlers (Γ.reindex f) (fun i => p (f i)) (fun i => q (f i)) :=
    Handlers.restrict (p := p) (q := fun i => (p i).all) second f (fun i => q (f i))
    (fun _ _ hj => List.mem_cons_of_mem _ hj)
  exact respond (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i))
    (fun i => a (f i)) ha sub

end GI.LogSquared.Feedback.Pass
end
