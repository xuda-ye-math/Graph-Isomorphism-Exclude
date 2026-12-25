module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Schedule
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Execute

@[expose] public section

/-!
# Replaying nested instructions on a partial answer tape

The loop uses only the certified instruction count, a bound for the
local words, and a bound for the final answer. The running stack
fits in the product of these bounds. The complete transcript is not
an input, and no accumulated answer list is stored on the stack.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

private theorem flatten {Q : Type} {E : Step Q} (l : List (Tick E)) (d : Q → Script) :
    (List.finRange l.length).flatMap (fun j => (l.get j).log.flatMap d) =
      (l.flatMap Tick.log).flatMap d := by
  have eq : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  rw [List.flatMap_assoc]
  exact (List.flatMap_map (l := List.finRange l.length) (f := l.get)
    (g := fun v => v.log.flatMap d)).symm.trans
      (congrArg (List.flatMap (fun v => v.log.flatMap d)) eq)

variable {α β : Type} {Γ : Context α} {Q : α → Type}
    {E : ∀ i, Step (Q i)} {display : ∀ i, Q i → Script}

variable {x z : α → Bits} {u n Z : α → ℕ} {q : ∀ i, List (Q i)}

theorem Effective.plays (eff : Effective Γ E display)
    (trace : ∀ i, Trace (E i) (u i) (x i) (z i) (q i) (n i))
    (hx : Word Γ x) (hu : Num Γ u) (hn : Num Γ n) (hZ : Num Γ Z)
    (hz : ∀ i, (z i).length ≤ Z i) :
    Plays Γ (fun i => (q i).flatMap (display i)) z := by
  choose l chain first script length using fun i => schedule (trace i) (hz i)
  let N := fun i => (l i).length
  let B := fun i => room (u i) (n i) (Z i)
  let read := fun i (j : Fin (N i)) => ((l i).get j).log.flatMap (display i)
  let w := fun i => tape (stopped (z i)) (l i)
  have start : Word Γ (fun i => w i 0) :=
    (begin_word (t := fun _ => []) hx (Word.const _ [])).congr (fun i => (first i).symm)
  have count : Num Γ N := hn.congr (fun i => (length i).symm)
  have cap : Num Γ B := (hZ.add (Num.const Γ 1)).add
    (hn.mul (((Num.const Γ 2).mul hu).add (Num.const Γ 2)))
  have turn : Fold.Turn Γ N read w := by
    intro β Δ e inc j _ old
    have here := old.congr (fun i => (enter (z := stopped (z (e i))) (l (e i)) (j i)).symm)
    exact (eff.tick inc (fun i => (l (e i)).get (j i)) here).congr
      (fun _ => rfl) (fun i => (chain (e i)).link (j i))
  have run := Plays.fold start count turn cap (fun i j _ => (chain i).bound j)
  have out : Plays Γ (fun i => (q i).flatMap (display i)) (fun i => stopped (z i)) := by
    apply run.congr
    · intro i
      exact (flatten (l i) (display i)).trans
        (congrArg (List.flatMap (display i)) (script i))
    exact fun i => Chain.last le_rfl
  exact out.finish (fun _ answer => (answer.drop (Num.const _ 1)).congr (fun _ => rfl))

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

