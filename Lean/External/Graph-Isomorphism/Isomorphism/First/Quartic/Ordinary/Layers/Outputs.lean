module

public import Isomorphism.First.Quartic.Ordinary.Layers.Protocol

@[expose] public section

/-!
# Returning from the row service

An absent row coset ends the current stage. Otherwise the secondary
handler is run on the packed fiber. The handler needs to be available
only for a request on the actual path of this stage.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α β : Type} {Γ : Formula.Context α} {x : α → Input} {b : Bool}
    {p : ∀ i, Flow (x i) b} {q : ∀ i, ((x i).stage b).Dialogue}

theorem Secondary.restrict (h : Secondary Γ p q) (f : β → α)
    (t : ∀ i, ((x (f i)).stage b).Dialogue)
    (inc : ∀ i a, a ∈ (p (f i)).path (t i) → a ∈ (p (f i)).path (q (f i))) :
    Secondary (Γ.reindex f) (fun i => p (f i)) t := by
  intro δ g w z mem hw
  exact h (f ∘ g) w z (fun i => inc (g i) _ (mem i)) hw

theorem PlaysAt.same (h : PlaysAt Γ p q) {r : ∀ i, ((x i).stage b).Dialogue}
    (eq : ∀ i, q i = r i) : PlaysAt Γ p r := by
  rw [← funext eq]
  exact h

theorem PlaysAt.absent {p : ∀ i, Flow (x i) b}
    (he : ∀ i, q i = .done none) : PlaysAt Γ p q := by
  rw [funext he]
  exact Plays.done (Word.bit _ false)

variable {P : Input → Prop} (op : Operations P) (hx : Given Γ x) (ok : ∀ i, P (x i))
    (w : ∀ i, (x i).Pair) (hw : Word Γ (fun i => (x i).pair (w i)))

include op hx ok hw

theorem packed (z : ∀ i, (x i).Twin b (w i))
    (hz : Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i))))
    (second : Secondary Γ p
      (fun i => ((x i).stage b).finish (p i).fee (w i) (some (z i)))) :
    PlaysAt Γ p (fun i => ((x i).stage b).finish (p i).fee (w i) (some (z i))) := by
  let r := fun i => (p i).service (.paired (w i) (z i))
  have req := op.pack hx ok b w z hw hz
  have call : Plays Γ (fun i => (p i).trace (.paired (w i) (z i)))
      (fun i => ((x i).Second b (w i) (z i)).encodeReply (r i)) :=
    second id w z (fun i => List.mem_cons_self) req
  have out : Plays Γ (fun i => (p i).trace (.paired (w i) (z i)))
      (fun i => (x i).answer (((x i).stage b).output (w i) (z i) (r i))) := by
    refine Plays.finish (l := fun i => (p i).trace (.paired (w i) (z i)))
      (u := fun i => ((x i).Second b (w i) (z i)).encodeReply (r i))
      (v := fun i => (x i).answer (((x i).stage b).output (w i) (z i) (r i))) call ?_
    intro δ f hr
    exact op.output (hx.reindex f) (fun i => ok (f i)) b (fun i => w (f i))
      (fun i => z (f i)) (hw.reindex f) (hz.reindex f) (fun i => r (f i)) hr
  exact Plays.congr (l := fun i => (p i).trace (.paired (w i) (z i)))
    (u := fun i => (x i).answer (((x i).stage b).output (w i) (z i) (r i))) out
    (fun _ => (List.append_nil _).symm) (fun _ => rfl)

theorem finish (a : ∀ i, Option ((x i).Twin b (w i)))
    (ha : Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (a i)))
    (second : Secondary Γ p (fun i => ((x i).stage b).finish (p i).fee (w i) (a i))) :
    PlaysAt Γ p (fun i => ((x i).stage b).finish (p i).fee (w i) (a i)) := by
  have test := emptyBit (z := a) (fun i => Rows.reply ((x i).stage b) (w i)) ha
    (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro δ f he
    apply PlaysAt.absent (p := fun i => p (f i))
      (q := fun i => ((x (f i)).stage b).finish (p (f i)).fee (w (f i)) (a (f i)))
    intro i
    rw [he i]
    rfl
  · intro δ f z he
    let t := fun i => ((x (f i)).stage b).finish (p (f i)).fee (w (f i)) (some (z i))
    have hz : Word (Γ.reindex f)
        (fun i => Rows.reply ((x (f i)).stage b) (w (f i)) (some (z i))) :=
      (ha.reindex f).congr (fun i => congrArg (Rows.reply _ _) (he i))
    have sub : Secondary (Γ.reindex f) (fun i => p (f i)) t :=
      Secondary.restrict (p := p) (q := fun i => ((x i).stage b).finish (p i).fee (w i) (a i))
        second f t (by
      intro i j hj
      rw [he i]
      exact hj)
    have res : PlaysAt (Γ.reindex f) (fun i => p (f i)) t := packed (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) (fun i => w (f i))
      (hw.reindex f) z hz sub
    exact PlaysAt.same (p := fun i => p (f i)) (q := t) res
      (r := fun i => ((x (f i)).stage b).finish (p (f i)).fee (w (f i)) (a (f i)))
      (fun i => congrArg (((x (f i)).stage b).finish (p (f i)).fee (w (f i))) (he i).symm)

end GI.Quartic.OrdinaryRAM.Regular.Layers
