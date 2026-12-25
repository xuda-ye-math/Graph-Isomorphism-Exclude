module

public import GIMachine.Quartic.Solvable.Selection.Stage
public import GIMachine.Quartic.Solvable.Selection.Derived

@[expose] public section

/-!
# From a stage transition to the entire selection loop

The loop holds its current stage on completion. Running it to the
uniform fuel bound and then reading one final transition returns the
same decision as the semantic early return. Intermediate states never
contain matrices for the selected blocks.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.FiniteAlgebra.Dispatch.Frame.Stage (initial rank_bound)

def next (B : Frame) (hn : 0 < B.N.dimension) (X : B.N.Stage) :=
  advance B X (X.step hn)

def clock (B : Frame) := (Fintype.card B.P ^ 2 + 1) ^ 2

def travel (B : Frame) (hn : 0 < B.N.dimension) (X : B.N.Stage) (k : ℕ) :=
  (next B hn)^[k] X

theorem terminal (B : Frame) (hn : 0 < B.N.dimension) (X : B.N.Stage) (k : ℕ)
    (hk : X.rank < k) :
    (travel B hn X k).step hn =
      .done (Dispatch.Frame.Stage.run hn k X hk).decision := by
  unfold travel
  induction k generalizing X with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    rw [Dispatch.Frame.Stage.run]
    cases hm : X.step hn with
    | done d =>
      have fix : next B hn X = X := by rw [next,hm,advance]
      rw [Function.iterate_fixed fix]
      exact hm
    | grow Y he ht =>
      rw [Function.iterate_succ_apply,next,hm,advance]
      exact ih Y (Nat.lt_of_lt_of_le (Dispatch.Frame.Stage.grow_lt he ht)
        (Nat.le_of_lt_succ hk))
    | restart Y ht =>
      rw [Function.iterate_succ_apply,next,hm,advance]
      exact ih Y (Nat.lt_of_lt_of_le (Dispatch.Frame.Stage.restart_lt ht)
        (Nat.le_of_lt_succ hk))

def finish (B : Frame) (hn : 0 < B.N.dimension) :=
  travel B hn (initial B.N hn) (clock B)

theorem finish_eq (B : Frame) (hn : 0 < B.N.dimension) :
    move B (finish B hn) ((finish B hn).step hn) =
      Codec.nat.put 0 ++ B.decision (B.N.search hn).decision := by
  unfold finish
  rw [terminal B hn (initial B.N hn) (clock B) (rank_bound _)]
  rfl

private theorem square {n : α → ℕ} (h : Num Γ n) : Num Γ (fun i => n i ^ 2) :=
  (h.mul h).congr (fun _ => (pow_two _).symm)

private theorem travel_zero (B : Frame) (hn : 0 < B.N.dimension) (X : B.N.Stage) :
    travel B hn X 0 = X := rfl

private theorem travel_step (B : Frame) (hn : 0 < B.N.dimension) (X : B.N.Stage) (i : ℕ) :
    travel B hn X (i+1) = next B hn (travel B hn X i) :=
  Function.iterate_succ_apply' _ _ _

private theorem next_word (ev : Evaluator) (h : Data Γ F)
    (hn : ∀ i, 0 < (F i).N.dimension) (X : ∀ i, (F i).N.Stage)
    (hx : Word Γ (fun i => stage (F i) (X i))) :
    Word Γ (fun i => stage (F i) (next (F i) (hn i) (X i))) :=
  advance_word (F := F) (X := X) (fun i => (X i).step (hn i)) hx
    (ev (Visible.read h hx) hn)

attribute [local irreducible] travel

theorem loop (ev : Evaluator) (h : Data Γ F) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => stage (F i) (finish (F i) (hn i))) := by
  let X := fun i => initial (F i).N (hn i)
  let Y := fun i => travel (F i) (hn i) (X i)
  let w := fun i j => stage (F i) (Y i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Data Δ (fun z => F z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply (next_word ev hd (fun z => hn z.1) (fun z => Y z.1 z.2) old).congr
    intro z
    simp only [w,Y,travel_step]
  have start : Word Γ (fun i => w i 0) := by
    apply (First.Labels.writePair (residual h) (residual h)).congr
    intro i
    simp only [w,Y,travel_zero]
    rfl
  have ticks := square ((square (card h)).add (Num.const _ 1))
  have size := Atom.Probe.space_num h.degree (h.degree.mul h.degree)
  exact Word.iterate (v := w) start ticks step
    (((Num.const Γ 3).mul size).add (Num.const Γ 1)) (fun _ _ _ => small _ _)

theorem run (ev : Evaluator) (h : Data Γ F) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).decision ((F i).N.search (hn i)).decision) := by
  have last : Visible Γ F (fun i => finish (F i) (hn i)) := Visible.read h (loop ev h hn)
  have done := (ev last hn).congr (fun i => finish_eq (F i) (hn i))
  exact (First.Labels.readNat done).2

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
