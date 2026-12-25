module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reverse

@[expose] public section

/-!
# Compiling a conjunction from random access to its operands

Only the compact accumulator survives between calls. The word at each
iteration is the reply for the corresponding suffix of the actual list.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session}

theorem conjunction (hd : ∀ i, 1 ≤ (x i).d) (c : ∀ i, List (x i).Value)
    (live : Ready Γ x (fun i => (x i).conjunction (hd i) (c i)))
    (hn : Num Γ (fun i => (c i).length))
    (cell : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (c (e i)).length, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => (x (e i)).reply ((c (e i)).get (j i)))) :
    Executes Γ x (fun i => (x i).conjunction (hd i) (c i)) := by
  let n := fun i => (c i).length
  let u := fun i k => (x i).result ((x i).suffix (hd i) (c i) k)
  let p := fun i j => (x i).visible ((x i).turn (hd i) (c i) j)
  have start : Word Γ (fun i => u i 0) := by
    apply live.toBase.start.congr
    intro i
    dsimp only [u]
    rw [(x i).suffix_zero]
    rfl
  have step : Fold.Turn Γ n p u := by
    intro β Δ e inc j hj state
    have current := (live.weaken inc).restrict
      (fun i => (x (e i)).used ((x (e i)).turn (hd (e i)) (c (e i)) (j i)))
      (fun i => (x (e i)).turn_used (hd (e i)) (c (e i)) (j i))
    let idx := fun i => (x (e i)).index (c (e i)) (j i)
    have value := cell inc idx ((hn.weaken inc).sub (hj.add (Num.const _ 1)))
    have run := current.toBase.meet (fun i => hd (e i))
      (fun i => (x (e i)).operand (c (e i)) (j i))
      (fun i => ((x (e i)).suffix (hd (e i)) (c (e i)) (j i).val).run (x (e i)).f)
      value state current.port
    exact Plays.congr run (fun _ => rfl)
      (fun i => (x (e i)).suffix_value (hd (e i)) (c (e i)) (j i))
  have cap := Cap.fixed_power (live.degree.add (Num.const _ 2)) 7
  have run := Plays.fold (p := p) (u := u) start hn step cap (by
    intro i j _
    let s := (c i).drop ((c i).length-j)
    exact Graph.FirstPlans.Frame.Layers.Primitive.display_length (x i).R _
      (Listed.conjunction_compact (x i).R (x i).r (x i).t (hd i) (x i).f s)
      (Nat.le_succ _) (Nat.le_add_left _ _))
  apply Plays.congr run
  · intro i
    dsimp only
    rw [Session.visible,(x i).conjunction_requests,List.flatMap_assoc]
  · intro i
    dsimp only [u]
    rw [(x i).suffix_full]

end GI.Quartic.TableRAM

