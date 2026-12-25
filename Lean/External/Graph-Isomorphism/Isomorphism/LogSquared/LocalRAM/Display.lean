module

public import Isomorphism.LogSquared.LocalRAM.Route

@[expose] public section

/-!
# Dispatch on a visible row family

The empty case performs only a projection. In the other case, play
the full row script before deciding whether to ask the paired question.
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
    (w : ∀ i, (x i).Pair) (hw : Word Γ (fun i => (x i).pair (w i)))

include op hx ok hw

theorem enabled (second : Handlers Γ p (fun i => (p i).display (w i))) :
    Played Γ p (fun i => (p i).display (w i)) := by
  let a := fun i => (p i).service (.rows (w i))
  let q := fun i => ((x i).stage b).finish (p i).fee (w i) (a i)
  let y := fun i => Regular.Rows.reply ((x i).stage b) (w i) (a i)
  have call : Plays Γ (fun i => (p i).trace (.rows (w i))) y :=
    second.rows id w (fun _ => List.mem_cons_self) hw
  refine Plays.bind call (r := fun i => (p i).calls (q i))
    (v := fun i => (p i).result (q i)) ?_
  intro β f ha
  have sub := second.restrict f (fun i => q (f i)) (fun _ _ hj => List.mem_cons_of_mem _ hj)
  have out := finish (p := fun i => (p (f i)).shell) op (hx.reindex f) (fun i => ok (f i))
    (fun i => w (f i)) (hw.reindex f) (fun i => a (f i)) ha sub.paired
  exact Plays.congr (l := fun i => (p (f i)).shell.calls (q (f i)))
    (u := fun i => (p (f i)).result (q (f i))) out
    (fun i => (p (f i)).after_row (w (f i)) (a (f i))) (fun _ => rfl)

theorem display (second : Handlers Γ p
    (fun i => ((x i).stage b).displayStep (p i).fee (w i))) :
    Played Γ p (fun i => ((x i).stage b).displayStep (p i).fee (w i)) := by
  apply Plays.ifTest (op.empty hx ok b)
  · intro β f zero
    have h := op.skip (hx.reindex f) (fun i => ok (f i)) (fun i => w (f i)) (hw.reindex f)
    have returned : Played (Γ.reindex f) (fun i => p (f i))
        (fun i => .done ((x (f i)).F.skipPairs (w (f i)))) := Plays.done h
    apply Played.same returned
      (r := fun i => ((x (f i)).stage b).displayStep (p (f i)).fee (w (f i)))
    intro i
    rw [Stage.displayStep,ite_eq_left (zero i)]
  · intro β f nonzero
    let q := fun i => (p (f i)).display (w (f i))
    have eq (i) : q i = ((x (f i)).stage b).displayStep (p (f i)).fee (w (f i)) := by
      rw [Stage.displayStep,ite_eq_right (nonzero i)]
    have sub : Handlers (Γ.reindex f) (fun i => p (f i)) q :=
      Handlers.restrict (p := p) (q := fun i => ((x i).stage b).displayStep (p i).fee (w i))
        second f q (by
      intro i j h
      rw [← eq i]
      exact h)
    exact Played.same (p := fun i => p (f i)) (q := q) (enabled (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i))
      (fun i => w (f i)) (hw.reindex f) sub) eq

end GI.LogSquared.Feedback.Pass
end
