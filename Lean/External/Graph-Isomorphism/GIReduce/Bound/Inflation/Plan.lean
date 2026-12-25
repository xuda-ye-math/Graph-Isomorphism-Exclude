module

public import GIReduce.Bound.Inflation.Leaves

@[expose] public section

/-!
# A complete normal chain for the small-index projection

Each step is chosen by subgroup inclusions and order comparisons
computed on the original permutation cover. Use the small listing
whenever possible. A large elementary layer with solvable action
uses the existing affine algorithm. All other large layers use a
bounded affine problem or the perfect-factor diagonal.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.ChiefStep

variable {d cap : ℕ} {J : TopBase d} {B U : Slice J}

theorem perfect_derived (hp : Group.IsPerfect (B.factor U)) :
    U.group ≤ (B.derived U).group := by
  let q := QuotientGroup.mk' B.group
  have he : U.group.map q ≤ ⁅U.group,U.group⁆.map q := by
    rw [Subgroup.map_commutator]
    exact (Subgroup.isPerfect_iff.mp hp).ge
  rw [Subgroup.map_le_iff_le_comap,Subgroup.comap_map_eq,
    show q.ker = B.group from QuotientGroup.ker_mk' _,sup_comm] at he
  exact he

theorem elementary (hl : ¬ U.group ≤ (B.derived U).group) (hc : B.Classified U) :
    Elementary (B.factor U) := by
  rcases hc with ⟨h,_⟩|⟨hp,_⟩
  · exact h
  exact False.elim (hl (perfect_derived hp))

theorem perfect (hb : J.cover.denominator ≤ B.group) (h : B.group < U.group)
    (hl : U.group ≤ (B.derived U).group) (hc : B.Classified U) : PerfectStep B U := by
  rcases hc with ⟨⟨ha,_⟩,_⟩|⟨hp,hm⟩
  · have := B.perfect U hl
    have := B.nontrivial U h
    exact False.elim (Group.IsPerfect.not_isSolvable (B.factor U) inferInstance)
  exact PerfectStep.of_minimal hb h hp hm

inductive Mode (cap : ℕ) (B U : Slice J)
  | basic (m : Method cap B U)
  | vector (v : B.VectorLayer U) (hs : B.NoSolvable U) (hl : cap < B.width U)
  | chief (w : PerfectStep B U) (hl : cap < B.width U)

def choose (cap : ℕ) (B : Slice J) (hb : J.cover.denominator ≤ B.group)
    (z : B.Selected (.full J)) : Mode cap B z.node.upper := by
  let U := z.node.upper
  if h : B.width U ≤ cap then exact .basic (.listed h)
  else
    match z.action with
    | .solvable hs =>
      exact .basic (.linear hs (B.vector_of_classified U z.node.strict z.node.classified hs))
    | .remaining hs =>
      letI := U.leTest (B.derived U)
      if hl : U.group ≤ (B.derived U).group then
        exact .chief (perfect hb z.node.strict hl z.node.classified) (lt_of_not_ge h)
      else
        exact .vector (B.vectorLayer U z.node.strict (elementary hl z.node.classified)) hs
          (lt_of_not_ge h)

inductive Chain (cap : ℕ) : Slice J → Type
  | done (B : Slice J) (ht : B.group = ⊤) : Chain cap B
  | step (B : Slice J) (z : B.Found (.full J)) (m : Mode cap B z.upper)
      (next : Chain cap z.upper) : Chain cap B

namespace Chain

def build (cap : ℕ) (B : Slice J) (hb : J.cover.denominator ≤ B.group) : Chain cap B := by
  let T := Slice.full J
  letI := T.leTest B
  if he : T.group ≤ B.group then exact .done B (top_unique he)
  else
    let z := B.select T (lt_of_le_not_ge le_top he)
    exact .step B z.node (choose cap B hb z) (build cap z.node.upper (hb.trans z.node.strict.le))
termination_by J.degree^2 - B.rank
decreasing_by
  change J.degree^2 - z.node.upper.rank < J.degree^2 - B.rank
  have := B.rank_mono z.node.upper z.node.strict
  have := z.node.upper.rank_bound
  omega

def levels : {B : Slice J} → Chain cap B → ℕ
  | _, .done _ _ => 1
  | _, .step _ _ _ next => next.levels + 1

theorem rank (P : Chain cap B) : P.levels + B.rank ≤ J.degree^2 + 1 := by
  induction P with
  | done B => rw [levels]; have := B.rank_bound; omega
  | step B z _ _ ih =>
    rw [levels]
    have := B.rank_mono z.upper z.strict
    omega

theorem levels_bound (P : Chain cap B) : P.levels ≤ J.degree^2 + 1 :=
  le_trans (Nat.le_add_right _ _) P.rank

end Chain
end GI.Faithful.Inflated
