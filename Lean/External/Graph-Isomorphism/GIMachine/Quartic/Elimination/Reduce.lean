module

public import GIMachine.Quartic.Elimination.Strip

@[expose] public section

/-!
# Evaluating the linear normal form modulo a row span

The complete loop reads the prime, the width, the rows to be removed
and the argument. Only a row table and the evolving argument are kept
between successive pivots.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]

theorem reduceRows (cs : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a)))
    (xs : ∀ a, List (V a)) (v : ∀ a, V a) (hp : Num Γ p)
    (hc : Num Γ (fun a => (cs a).length)) (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hv : Word Γ (fun a => row (cs a) (v a))) :
    Word Γ (fun a => row (cs a) (FiniteAlgebra.reduceRows (xs a) (cs a) (v a))) := by
  let m := fun a => (cs a).length
  let state := fun a => stripStage (cs a) (xs a) (v a)
  let Δ := (Γ.bindFin m).adjoin (fun z => state z.1 z.2.val)
  have beginWord : Word Γ (fun a => state a 0) := by
    apply (First.Labels.writePair hx hv).congr
    intro a
    rw [show state a 0 = stripStage (cs a) (xs a) (v a) 0 from rfl,stripStage,List.take_zero]
    rfl
  have nextWord : Word Δ (fun z => state z.1 (z.2.val+1)) := by
    let u := fun z : Σ a, Fin (m a) => (cs z.1).take z.2.val
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ m).pull id some (fun _ _ => rfl)
    have hp' : Num Δ (fun z => p z.1) := (hp.liftFin m).pull id some (fun _ _ => rfl)
    have hc' : Num Δ (fun z => m z.1) := (hc.liftFin m).pull id some (fun _ _ => rfl)
    have h := strip (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
      (cs := fun z => cs z.1) (xs := fun z => retained (u z) (xs z.1))
      (v := fun z => FiniteAlgebra.reduceRows (xs z.1) (u z) (v z.1))
      (j := Sigma.snd) hp' hc' hj (Word.input Δ none)
    exact h.congr fun z => (strip_step (cs z.1) (xs z.1) (v z.1) z.2).symm
  have budget : Num Γ (fun a => stripBound (p a) (xs a).length (m a)) :=
    (((Num.const _ 2).mul (capacity_num hp (count hx) hc)).add (Num.const _ 1)).add
      ((hc.add (Num.const _ 1)).add (hc.mul hp))
  have run := Word.iterateFin (v := state) beginWord hc nextWord budget
    (fun _ _ _ => strip_bound ..)
  have last : Word Γ (fun a => stripState (cs a) (retained (cs a) (xs a))
      (FiniteAlgebra.reduceRows (xs a) (cs a) (v a))) :=
    run.congr fun a => by simp only [state,stripStage,List.take_length]
  exact (First.Labels.readPair last).2

end GI.RAM.Quartic.Elimination
