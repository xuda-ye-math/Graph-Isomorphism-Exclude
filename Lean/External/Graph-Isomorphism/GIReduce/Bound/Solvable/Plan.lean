module

public import GIReduce.Bound.Solvable.Search

@[expose] public section

/-!
# A single chain of small and affine comparisons

Use the listed kernel method up to the chosen threshold. For larger
sections use affine transport when their action permits it. Both
methods descend through one common chain, so the terminal quotient
is requested only once.
-/

namespace GI.Faithful.Layer

variable {d cap : ℕ} {J : TopBase d}

inductive Method (cap : ℕ) (B U : Slice J)
  | listed (hw : B.width U ≤ cap)
  | linear (hs : SolvableSection B.group U.group) (v : B.VectorLayer U)

inductive LinearPlan (cap : ℕ) : Slice J → Type
  | done (B : Slice J) (h : B.group = ⊤) : LinearPlan cap B
  | stop (B : Slice J) (z : B.Found (.full J))
      (h : cap < B.width z.upper) (hs : B.NoSolvable z.upper) : LinearPlan cap B
  | step (B : Slice J) (z : B.Found (.full J)) (m : Method cap B z.upper)
      (next : LinearPlan cap z.upper) : LinearPlan cap B

namespace LinearPlan

def build (cap : ℕ) (B : Slice J) : LinearPlan cap B := by
  let T := Slice.full J
  letI := T.leTest B
  if he : T.group ≤ B.group then exact .done B (top_unique he)
  else
    let z := B.select T (lt_of_le_not_ge le_top he)
    if hw : B.width z.node.upper ≤ cap then
      exact .step B z.node (.listed hw) (build cap z.node.upper)
    else
      match z.action with
      | .remaining hn => exact .stop B z.node (lt_of_not_ge hw) hn
      | .solvable hs =>
        exact .step B z.node
          (.linear hs (B.vector_of_classified _ z.node.strict z.node.classified hs))
          (build cap z.node.upper)
termination_by J.degree^2 - B.rank
decreasing_by
  all_goals
    change J.degree^2 - z.node.upper.rank < J.degree^2 - B.rank
    have := B.rank_mono z.node.upper z.node.strict
    have := z.node.upper.rank_bound
    omega

variable {B : Slice J}

def last : {B : Slice J} → LinearPlan cap B → Slice J
  | _, .done B _ => B
  | _, .stop B _ _ _ => B
  | _, .step _ _ _ next => next.last

theorem ascending (P : LinearPlan cap B) : B.group ≤ P.last.group := by
  induction P with
  | done => exact le_rfl
  | stop => exact le_rfl
  | step B z _ _ ih => exact z.strict.le.trans ih

def levels : {B : Slice J} → LinearPlan cap B → ℕ
  | _, .done _ _ => 1
  | _, .stop _ _ _ _ => 1
  | _, .step _ _ _ next => next.levels + 1

def probes : {B : Slice J} → LinearPlan cap B → ℕ
  | _, .done _ _ => 0
  | _, .stop _ z _ _ => z.visits
  | _, .step _ z _ next => next.probes + z.visits

theorem levels_rank (P : LinearPlan cap B) : P.levels + B.rank ≤ J.degree^2 + 1 := by
  induction P with
  | done B => rw [levels]; have := B.rank_bound; omega
  | stop B => rw [levels]; have := B.rank_bound; omega
  | step B z _ _ ih =>
    rw [levels]
    have := B.rank_mono z.upper z.strict
    omega

theorem levels_bound (P : LinearPlan cap B) : P.levels ≤ J.degree^2 + 1 :=
  le_trans (Nat.le_add_right _ _) P.levels_rank

theorem probes_bound (P : LinearPlan cap B) : P.probes ≤ (J.degree^2 + 1) * J.degree^2 := by
  apply le_trans _ (Nat.mul_le_mul_right _ P.levels_bound)
  induction P with
  | done => exact Nat.zero_le _
  | stop B z =>
    rw [probes,levels,one_mul]
    exact (Nat.le_add_right z.visits _).trans (z.bound.trans (Slice.full J).rank_bound)
  | step B z _ _ ih =>
    rw [probes,levels,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.le_add_right z.visits _).trans
      (z.bound.trans (Slice.full J).rank_bound))

def barrier : {B : Slice J} → (P : LinearPlan cap B) →
    (h : J.cover.denominator ≤ P.last.group) → P.last.group ≠ ⊤ →
    {w : Barrier (P.last.enlarge h) cap // w.NoSolvable}
  | _, .done _ ht, _, hn => False.elim (hn ht)
  | _, .stop B z hw hs, _, _ =>
    ⟨⟨⟨z.upper.group,z.upper.normal,z.upper.gens,z.upper.generated,z.upper.length⟩,
      z.strict,hw.trans_eq (B.width_eq z.upper z.strict.le),z.classified⟩,hs⟩
  | _, .step _ _ _ next, h, hn => next.barrier h hn

theorem complete (P : LinearPlan cap B) (hs : Group.IsSolvable B.cover.denote) :
    P.last.group = ⊤ := by
  induction P with
  | done B ht => exact ht
  | stop B z _ hn =>
    let _ := ChiefStep.section_normal (B := B.group) (U := z.upper.group)
    exact False.elim (hn B.group B.normal le_rfl z.strict
      (solvableAction_of_solvable (B.factor z.upper)))
  | step B z _ _ ih => exact ih (B.solvable_above _ hs z.strict.le)

end LinearPlan
end GI.Faithful.Layer
