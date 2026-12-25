module

public import Isomorphism.First.Quartic.Ordinary.Layers.Outputs

@[expose] public section

/-!
# Deciding whether to display a row family

The empty branch projects the fitted correlation. The other branch
issues one row request, reads its answer and continues only if that
answer contains a coset.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} {b : Bool}
    {p : ∀ i, Flow (x i) b} {P : Input → Prop}
    (op : Operations P) (hx : Given Γ x) (ok : ∀ i, P (x i))
    (view : Word Γ (fun i => (p i).view))
    (w : ∀ i, (x i).Pair) (hw : Word Γ (fun i => (x i).pair (w i)))

abbrev Flow.display {x : Input} (p : Flow x b) (w : x.Pair) : (x.stage b).Dialogue :=
  .ask (.rows w) ((x.stage b).finish p.fee w)

include op hx ok hw view

theorem enabled (second : Secondary Γ p (fun i => (p i).display (w i))) :
    PlaysAt Γ p (fun i => (p i).display (w i)) := by
  let a := fun i => (p i).service (.rows (w i))
  let q := fun i => ((x i).stage b).finish (p i).fee (w i) (a i)
  let y := fun i => Rows.reply ((x i).stage b) (w i) (a i)
  have call : Plays Γ (fun i => (p i).trace (.rows (w i))) y :=
    Plays.congr (Plays.ask (row_word view b w hw) y) (fun i => ((p i).rows (w i)).symm)
      (fun _ => rfl)
  refine Plays.bind call (r := fun i => (p i).calls (q i))
    (v := fun i => (p i).result (q i)) ?_
  intro β f ha
  have sub : Secondary (Γ.reindex f) (fun i => p (f i)) (fun i => q (f i)) :=
    Secondary.restrict (p := p) (q := fun i => (p i).display (w i)) second f (fun i => q (f i))
    (fun _ _ hj => List.mem_cons_of_mem _ hj)
  exact finish (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) (fun i => w (f i))
    (hw.reindex f) (fun i => a (f i)) ha sub

theorem display (second : Secondary Γ p
    (fun i => ((x i).stage b).displayStep (p i).fee (w i))) :
    PlaysAt Γ p (fun i => ((x i).stage b).displayStep (p i).fee (w i)) := by
  apply Plays.ifTest (op.empty hx ok b)
  · intro β f zero
    have h := op.skip (hx.reindex f) (fun i => ok (f i)) (fun i => w (f i)) (hw.reindex f)
    have returned : PlaysAt (Γ.reindex f) (fun i => p (f i))
        (fun i => .done ((x (f i)).F.skipPairs (w (f i)))) := Plays.done h
    apply PlaysAt.same returned
      (r := fun i => ((x (f i)).stage b).displayStep (p (f i)).fee (w (f i)))
    intro i
    rw [Stage.displayStep,ite_eq_left (zero i)]
  · intro β f nonzero
    let q := fun i => (p (f i)).display (w (f i))
    have eq (i) : q i = ((x (f i)).stage b).displayStep (p (f i)).fee (w (f i)) := by
      rw [Stage.displayStep,ite_eq_right (nonzero i)]
    have sub : Secondary (Γ.reindex f) (fun i => p (f i)) q :=
      Secondary.restrict (p := p) (q := fun i => ((x i).stage b).displayStep (p i).fee (w i))
        second f q (by
      intro i j h
      rw [← eq i]
      exact h)
    exact PlaysAt.same (p := fun i => p (f i)) (q := q) (enabled (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) (view.reindex f)
      (fun i => w (f i)) (hw.reindex f) sub) eq

end GI.Quartic.OrdinaryRAM.Regular.Layers
