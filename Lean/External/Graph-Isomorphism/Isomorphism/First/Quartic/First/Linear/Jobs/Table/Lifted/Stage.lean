module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.History

@[expose] public section

/-!
# Running one hierarchy from a sequence of matrix executions

The bound is the original orbit size. Each turn stores at most one
current packet. Only its active case enters the matrix procedure.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First
open GI.Graph.FirstPlans.Frame.Layers (packet)

def Stages : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Instance), Data Γ x →
    ∀ t : ∀ i, Progress (x i), Word Γ (fun i => (t i).board.word) →
    ∀ h : ∀ i, 2 ≤ (t i).board.n,
    let p := fun i => (t i).part (h i)
    Available Γ (fun i => (x i).session) (fun i => (x i).session.used (p i)) →
    Plays Γ (fun i => (x i).session.visible (p i)) (fun i =>
      (packet (x i).R ((t i).board.upper (h i)) ((p i).run (x i).f)).encode)

namespace Stages

variable {α : Type} {Γ : Context α} (stage : Stages)
    (x : α → Instance) (data : Data Γ x) (t : ∀ i, Progress (x i))
    (word : Word Γ (fun i => (t i).board.word))
    (live : Ready Γ (fun i => (x i).session) (fun i => (t i).rest))
include stage data word live

theorem tick :
    Plays Γ (fun i => (t i).events) (fun i => (t i).next.board.word) := by
  have hn := Session.Board.rows (b := fun i => (t i).board) word
  apply Plays.cases (Fold.isLess (Num.const Γ 1) hn)
  · let f := @Subtype.val α (fun i => 1 < (t i).board.n)
    let h : ∀ i : {i // 1 < (t i).board.n}, 2 ≤ (t (f i)).board.n := fun i => i.property
    have offered := (live.reindex f).restrict (fun i => (x (f i)).session.used ((t (f i)).part (h i)))
      (fun i => (t (f i)).inside (h i))
    have run := stage (fun i => x (f i)) (data.reindex f) (fun i => t (f i))
      (word.reindex f) h offered
    apply Plays.congr run
    · intro i
      rw [Progress.events,dite_eq_left (h i)]
    · intro i
      rw [Progress.next,dite_eq_left (h i)]
      rfl
  · let f := @Subtype.val α (fun i => ¬ 1 < (t i).board.n)
    apply Plays.congr (Plays.done (word.reindex f))
    · intro i
      rw [Progress.events,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
    · intro i
      rw [Progress.next,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
      rfl

theorem transitive :
    Executes Γ (fun i => (x i).session) (fun i => (t i).rest) := by
  let u := fun i j => ((t i).state j).board.word
  let p := fun i (j : Fin (t i).board.n) => (t i).script j.val
  have turn : Fold.Turn Γ (fun i => (t i).board.n) p u := by
    intro β Δ e inc j _ seen
    let step := fun i => (t (e i)).state (j i).val
    have current := (live.weaken inc).restrict (fun i => (x (e i)).session.used (step i).rest)
      (fun i => (t (e i)).included (j i).val)
    exact stage.tick (fun i => x (e i)) (data.weaken inc) step seen current
  have cap := Cap.fixed_power ((Num.const Γ 16).add data.input.length) 14
  have run := Plays.fold (p := p) (u := u) word (Session.Board.rows (b := fun i => (t i).board) word)
    turn cap (fun i j _ => ((t i).state j).board.length)
  have done := Plays.congr run (r := fun i => (x i).session.visible (t i).rest)
    (v := fun i => (t i).terminal.word) (fun i => (t i).full) (fun _ => rfl)
  apply Plays.finish done
  intro β e endWord
  let a := fun i => (t (e i)).zero
  exact (Session.Board.value (b := fun i => (t (e i)).terminal) endWord a a
    (Num.const _ 0) (Num.const _ 0)).congr (fun i => (t (e i)).finalCell.symm)

end Stages

end GI.Quartic.TableRAM.Lifted
