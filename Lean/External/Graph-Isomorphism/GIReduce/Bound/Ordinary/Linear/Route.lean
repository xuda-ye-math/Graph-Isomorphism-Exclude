module

public import GIReduce.Bound.Ordinary.Linear.Return

@[expose] public section

/-!
# Stopping at a prescribed normal subgroup

Search only inside the supplied upper endpoint. Every successful
step lifts over either an affordable quotient or an elementary
section with solvable action. A failed search exhibits the exact
section which prevents another such step.
-/

namespace GI.Faithful.Layer

variable {d cap : ℕ} {J : TopBase d}

inductive Stairs (cap : ℕ) (T : Slice J) : Slice J → Type
  | done (B : Slice J) (h : B.group = T.group) : Stairs cap T B
  | stop (B : Slice J) (z : B.Found T)
      (large : cap < B.width z.upper) (hard : B.NoSolvable z.upper) : Stairs cap T B
  | step (B : Slice J) (z : B.Found T) (m : Method cap B z.upper)
      (next : Stairs cap T z.upper) : Stairs cap T B

namespace Stairs

def build (cap : ℕ) (T B : Slice J) (h : B.group ≤ T.group) : Stairs cap T B := by
  letI := T.leTest B
  if he : T.group ≤ B.group then exact .done B (le_antisymm h he)
  else
    let z := B.select T (lt_of_le_not_ge h he)
    if hw : B.width z.node.upper ≤ cap then
      exact .step B z.node (.listed hw) (build cap T z.node.upper z.node.small)
    else
      match z.action with
      | .remaining hn => exact .stop B z.node (lt_of_not_ge hw) hn
      | .solvable hs =>
        exact .step B z.node
          (.linear hs (B.vector_of_classified _ z.node.strict z.node.classified hs))
          (build cap T z.node.upper z.node.small)
termination_by T.rank - B.rank
decreasing_by
  all_goals
    change T.rank - z.node.upper.rank < T.rank - B.rank
    have hh := B.rank_mono T (lt_of_le_not_ge h he)
    have hu := B.rank_mono z.node.upper z.node.strict
    omega

variable {B T : Slice J}

def last : {B : Slice J} → Stairs cap T B → Slice J
  | _, .done B _ => B
  | _, .stop B _ _ _ => B
  | _, .step _ _ _ next => next.last

def levels : {B : Slice J} → Stairs cap T B → ℕ
  | _, .done _ _ => 1
  | _, .stop _ _ _ _ => 1
  | _, .step _ _ _ next => next.levels + 1

def probes : {B : Slice J} → Stairs cap T B → ℕ
  | _, .done _ _ => 0
  | _, .stop _ z _ _ => z.visits
  | _, .step _ z _ next => next.probes + z.visits

variable (P : Stairs cap T B)

theorem ascending : B.group ≤ P.last.group := by
  induction P with
  | done => exact le_rfl
  | stop => exact le_rfl
  | step B z _ _ ih => exact z.strict.le.trans ih

theorem contained : P.last.group ≤ T.group := by
  induction P with
  | done _ h => exact h.le
  | stop _ z => exact z.strict.le.trans z.small
  | step _ _ _ _ ih => exact ih

theorem levels_rank : P.levels + B.rank ≤ J.degree^2 + 1 := by
  induction P with
  | done B => rw [levels]; have := B.rank_bound; omega
  | stop B => rw [levels]; have := B.rank_bound; omega
  | step B z _ _ ih =>
    rw [levels]
    have := B.rank_mono z.upper z.strict
    omega

theorem levels_bound : P.levels ≤ J.degree^2 + 1 :=
  le_trans (Nat.le_add_right _ _) P.levels_rank

theorem probes_bound : P.probes ≤ (J.degree^2 + 1) * J.degree^2 := by
  apply le_trans _ (Nat.mul_le_mul_right _ P.levels_bound)
  induction P with
  | done => exact Nat.zero_le _
  | stop _ z =>
    rw [probes,levels,one_mul]
    exact (Nat.le_add_right z.visits _).trans (z.bound.trans T.rank_bound)
  | step _ z _ _ ih =>
    rw [probes,levels,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.le_add_right z.visits _).trans (z.bound.trans T.rank_bound))

def obstruction : {B : Slice J} → (p : Stairs cap T B) → p.last.group ≠ T.group →
    {z : p.last.Found T // cap < p.last.width z.upper ∧ p.last.NoSolvable z.upper}
  | _, .done _ he, h => False.elim (h he)
  | _, .stop _ z h s, _ => ⟨z,h,s⟩
  | _, .step _ _ _ next, h => next.obstruction h

end Stairs
end GI.Faithful.Layer
