module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.History

@[expose] public section

/-!
# Physical execution of a bottom-up hierarchy

The loop bound is the initial number of rows, not the number of
transitions chosen by a hidden action. Every iteration tests the current
packet. Only a packet with at least two rows enters the stage routine.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (packet)

variable {α : Type} {Γ : Context α} {k : ℕ} {r : Rates}
  {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

/-- A single nonterminal stage. The answer is serialized as the
whole parent matrix with the induced columns of the input generators. -/
def StageRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    Header Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    ∀ h : ∀ i, 2 ≤ (b i).n,
    let p := fun i => (b i).stage (hd i) (U i) (h i)
    Available Γ x (fun i => (x i).used (p i)) →
    Plays Γ (fun i => (x i).visible (p i)) (fun i =>
      (packet (x i).R ((b i).upper (h i)) ((p i).run (x i).f)).encode)

theorem StageRuns.tick (stage : StageRuns M)
    (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (rate : ∀ i, (x i).r = r) (actual : ∀ i, HEq (U i) (M (x i).d (hd i)))
    (data : Header Γ x) (t : ∀ i, Session.Progress (hd i) (U i))
    (word : Word Γ (fun i => (t i).board.word))
    (live : Ready Γ x (fun i => (t i).rest)) :
    Plays Γ (fun i => (t i).events) (fun i => (t i).next.board.word) := by
  have hn := Session.Board.rows (b := fun i => (t i).board) word
  apply Plays.cases (Fold.isLess (Num.const Γ 1) hn)
  · let f := @Subtype.val α (fun i => 1 < (t i).board.n)
    let h : ∀ i : {i // 1 < (t i).board.n}, 2 ≤ (t (f i)).board.n := fun i => i.property
    have offered := (live.reindex f).restrict (fun i => (x (f i)).used ((t (f i)).part (h i)))
      (fun i => (t (f i)).inside (h i))
    have run := stage (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (data.reindex f)
      (fun i => (t (f i)).board) (word.reindex f) h offered
    apply Plays.congr run
    · intro i
      rw [Session.Progress.events,dite_eq_left (h i)]
    · intro i
      rw [Session.Progress.next,dite_eq_left (h i)]
      rfl
  · let f := @Subtype.val α (fun i => ¬ 1 < (t i).board.n)
    apply Plays.congr (Plays.done (word.reindex f))
    · intro i
      rw [Session.Progress.events,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
    · intro i
      rw [Session.Progress.next,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
      rfl

private theorem correct_of_heq {d : ℕ} (r s : Rates)
    (a : PrimitiveService r d k) (b : PrimitiveService s d k)
    (e : r = s) (same : HEq a b) (h : b.Correct) : a.Correct := by
  subst s
  exact (eq_of_heq same).symm ▸ h

theorem StageRuns.transitive (stage : StageRuns M) (correct : ∀ d hd, (M d hd).Correct) :
    TransitiveRuns M := by
  intro α Γ x hd U rate actual data b word live
  let t : ∀ i, Session.Progress (hd i) (U i) := fun i =>
    ⟨b i,correct_of_heq _ _ _ _ (rate i) (actual i) (correct _ _), live.good i⟩
  let u := fun i j => ((t i).state j).board.word
  let p := fun i (j : Fin (b i).n) => (t i).script j.val
  have turn : Fold.Turn Γ (fun i => (b i).n) p u := by
    intro β Δ e inc j _ seen
    let step := fun i => (t (e i)).state (j i).val
    have current := (live.weaken inc).restrict (fun i => (x (e i)).used (step i).rest)
      (fun i => (t (e i)).included (j i).val)
    exact stage.tick (fun i => x (e i)) (fun i => hd (e i)) (fun i => U (e i))
      (fun i => rate (e i)) (fun i => actual (e i)) (data.weaken inc) step seen current
  have cap := Cap.fixed_power ((Num.const Γ 16).add data.input.length) 14
  have run := Plays.fold (p := p) (u := u) word (Session.Board.rows (b := b) word)
    turn cap (fun i j _ => ((t i).state j).board.length)
  have done := Plays.congr run (r := fun i => (x i).visible (t i).rest)
    (v := fun i => (t i).terminal.word) (fun i => (t i).full) (fun _ => rfl)
  apply Plays.finish done
  intro β e endWord
  let a := fun i => (t (e i)).zero
  exact (Session.Board.value (b := fun i => (t (e i)).terminal) endWord a a
    (Num.const _ 0) (Num.const _ 0)).congr (fun i => (t (e i)).finalCell.symm)

end GI.Quartic.TableRAM

