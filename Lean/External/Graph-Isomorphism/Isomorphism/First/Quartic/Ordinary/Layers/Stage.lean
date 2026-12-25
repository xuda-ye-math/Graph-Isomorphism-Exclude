module

public import Isomorphism.First.Quartic.Ordinary.Layers.Display

@[expose] public section

/-!
# Running a whole stage

The first upper answer is interpreted on the original permutation
cover. The procedure never asks the row service when the upper
intersection is empty. Both heights use the same controller.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} {b : Bool}
    {p : ∀ i, Flow (x i) b} {P : Input → Prop}
    (op : Operations P) (hx : Given Γ x) (ok : ∀ i, P (x i))
    (view : Word Γ (fun i => (p i).view))

include op hx ok view

theorem respond (a : ∀ i, (x i).j.Reply)
    (ha : Word Γ (fun i => (x i).j.encodeReply (a i)))
    (second : Secondary Γ p (fun i => ((x i).stage b).respond (p i).fee (a i))) :
    PlaysAt Γ p (fun i => ((x i).stage b).respond (p i).fee (a i)) := by
  have test := emptyBit (A := fun i => GeneratorCoset (x i).j.cover.group)
    (z := a) (fun i => (x i).j.encodeReply) ha (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β f he
    apply PlaysAt.absent (p := fun i => p (f i))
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
    have sub : Secondary (Γ.reindex f) (fun i => p (f i)) q :=
      Secondary.restrict (p := p) (q := fun i => ((x i).stage b).respond (p i).fee (a i))
        second f q (by
      intro i j hj
      erw [he i]
      exact hj)
    have out : PlaysAt (Γ.reindex f) (fun i => p (f i)) q :=
      display (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) (view.reindex f) w hw sub
    have eq (i) : Query.charge (p (f i)).fee (q i) =
        ((x (f i)).stage b).respond (p (f i)).fee (a (f i)) := by
      erw [he i]
      rfl
    exact PlaysAt.same (q := fun i => .charge (p (f i)).fee (q i)) out eq

theorem stage (first : Plays Γ (fun i => (p i).trace .upper)
      (fun i => (x i).j.encodeReply ((p i).service .upper)))
    (second : Secondary Γ p (fun i => (p i).all)) :
    PlaysAt Γ p (fun i => (p i).all) := by
  let a := fun i => (p i).service .upper
  let q := fun i => ((x i).stage b).respond (p i).fee (a i)
  refine Plays.bind first (r := fun i => (p i).calls (q i))
    (v := fun i => (p i).result (q i)) ?_
  intro β f ha
  have sub : Secondary (Γ.reindex f) (fun i => p (f i)) (fun i => q (f i)) :=
    Secondary.restrict (p := p) (q := fun i => (p i).all) second f (fun i => q (f i))
    (fun _ _ hj => List.mem_cons_of_mem _ hj)
  exact respond (p := fun i => p (f i)) op (hx.reindex f) (fun i => ok (f i)) (view.reindex f)
    (fun i => a (f i)) ha sub

end GI.Quartic.OrdinaryRAM.Regular.Layers
