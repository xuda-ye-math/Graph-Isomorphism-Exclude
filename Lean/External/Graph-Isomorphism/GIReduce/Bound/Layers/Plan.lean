module

public import GIReduce.Bound.Layers.Search

@[expose] public section

/-!
# Ascending through every affordable normal layer

Each successful search increases the denominator. A terminal search
either reaches the whole cover or supplies an explicit large layer in
the remaining quotient. Both the number of levels and the total
number of calls to the splitting procedure have polynomial bounds.
-/

namespace GI.Faithful.Layer

open GI.ChiefStep

variable {d : ℕ} {J : TopBase d}

inductive Plan (cap : ℕ) : Slice J → Type
  | done (B : Slice J) (h : B.group = ⊤) : Plan cap B
  | stop (B : Slice J) (z : B.Found (.full J)) (h : cap < B.width z.upper) : Plan cap B
  | step (B : Slice J) (z : B.Found (.full J)) (h : B.width z.upper ≤ cap)
      (next : Plan cap z.upper) : Plan cap B

namespace Plan

def build (cap : ℕ) (B : Slice J) : Plan cap B := by
  let T := Slice.full J
  letI := T.leTest B
  if he : T.group ≤ B.group then exact .done B (top_unique he)
  else
    let z := B.search T (lt_of_le_not_ge le_top he)
    if hw : B.width z.upper ≤ cap then
      exact .step B z hw (build cap z.upper)
    else exact .stop B z (lt_of_not_ge hw)
termination_by J.degree^2 - B.rank
decreasing_by
  change J.degree^2 - z.upper.rank < J.degree^2 - B.rank
  have := B.rank_mono z.upper z.strict
  have := z.upper.rank_bound
  omega

variable {cap : ℕ} {B : Slice J}

def last : {B : Slice J} → Plan cap B → Slice J
  | _, .done B _ => B
  | _, .stop B _ _ => B
  | _, .step _ _ _ next => next.last

theorem ascending (P : Plan cap B) : B.group ≤ P.last.group := by
  induction P with
  | done => exact le_rfl
  | stop => exact le_rfl
  | step B z _ _ ih => exact z.strict.le.trans ih

theorem terminal (P : Plan cap B) :
    P.last.group = ⊤ ∨ Large (J.cover.group ⧸ P.last.group) cap := by
  induction P with
  | done B he => exact Or.inl he
  | stop B z hw =>
    rw [B.width_eq z.upper z.strict.le] at hw
    exact Or.inr ⟨B.factor z.upper,section_normal,hw,z.classified⟩
  | step _ _ _ _ ih => exact ih

def levels : {B : Slice J} → Plan cap B → ℕ
  | _, .done _ _ => 1
  | _, .stop _ _ _ => 1
  | _, .step _ _ _ next => next.levels + 1

def probes : {B : Slice J} → Plan cap B → ℕ
  | _, .done _ _ => 0
  | _, .stop _ z _ => z.visits
  | _, .step _ z _ next => next.probes + z.visits

theorem levels_rank (P : Plan cap B) : P.levels + B.rank ≤ J.degree^2 + 1 := by
  induction P with
  | done B => rw [levels]; have := B.rank_bound; omega
  | stop B => rw [levels]; have := B.rank_bound; omega
  | step B z _ _ ih =>
    rw [levels]
    have := B.rank_mono z.upper z.strict
    omega

theorem levels_bound (P : Plan cap B) : P.levels ≤ J.degree^2 + 1 :=
  le_trans (Nat.le_add_right _ _) P.levels_rank

theorem probe_cost (P : Plan cap B) : P.probes ≤ P.levels * J.degree^2 := by
  induction P with
  | done => exact Nat.zero_le _
  | stop B z =>
    rw [probes,levels,one_mul]
    exact (Nat.le_add_right z.visits _).trans (z.bound.trans (Slice.full J).rank_bound)
  | step B z _ _ ih =>
    rw [probes,levels,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.le_add_right z.visits _).trans
      (z.bound.trans (Slice.full J).rank_bound))

theorem probes_bound (P : Plan cap B) : P.probes ≤ (J.degree^2 + 1) * J.degree^2 :=
  P.probe_cost.trans (Nat.mul_le_mul_right _ P.levels_bound)

end Plan
end GI.Faithful.Layer
