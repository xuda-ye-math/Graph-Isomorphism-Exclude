module

public import GIReduce.Auxiliary.Projection.Round

@[expose] public section

/-!
# At most twice the ambient dimension many projection rounds

On the first failure the algorithm emits exactly one proper problem.
Otherwise it returns the common space and a unit representing the
shifted target, or rejects. We charge each attempted round for the
two complete generating lists and the two identity tests.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
variable {p k m j : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff) (c : Basis (Fin j) F B.coeff)
variable (R : State A B x y l r n)
variable (hl : listGroup l = ⊤) (hr : listGroup r = ⊤)

namespace State

abbrev Report (A : Side F G V) (B : Side F H V) (x y : V) (l : List G) (r : List H)
    (n : ℕ) := Outcome A B x y l r n × ℕ

omit [DecidableEq F] in
theorem route {T : State A B x y l r n} {s : ℕ} (e : T.stage = R.stage.next)
    (hs : (Stage.next^[s+1] R.stage).Stable) : (Stage.next^[s] T.stage).Stable := by
  rw [e,← Function.iterate_succ_apply]
  exact hs

def run (R : State A B x y l r n) (s : ℕ) (hs : (Stage.next^[s] R.stage).Stable) :
    Report A B x y l r n :=
  match s with
  | 0 => (R.finish d b a hs,0)
  | s+1 =>
    match R.round d b a c hl hr with
    | .inl z => (z,1)
    | .inr T =>
      let h := run T.val s (R.route T.property hs)
      (h.1,h.2+1)

theorem run_bound (s : ℕ) (hs : (Stage.next^[s] R.stage).Stable) :
    (R.run d b a c hl hr s hs).2 ≤ s := by
  induction s generalizing R with
  | zero => rw [run]
  | succ s ih =>
    rw [run]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _ _)

include b in
omit [DecidableEq F] in
theorem cap : (Stage.next^[2*n] R.stage).Stable := by
  let := Module.Finite.of_basis b
  simpa only [finrank_eq_card_basis b,Fintype.card_fin] using R.stage.stable_after

end State

variable (h : Cross A.operators B.operators) (x y : V)

def project : State.Report A B x y l r n :=
  let T := State.initial h x y b hl hr
  T.run d b a c hl hr (2*n) (T.cap b)

theorem project_bound :
    (project d b a c hl hr h x y).2 ≤ 2*n :=
  (State.initial h x y b hl hr).run_bound d b a c hl hr _ _

theorem scheduled_tests :
    (project d b a c hl hr h x y).2 * (l.length+r.length+2) ≤
      2*n*(l.length+r.length+2) :=
  Nat.mul_le_mul_right _ (project_bound d b a c hl hr h x y)

end GI.Auxiliary.Projection
