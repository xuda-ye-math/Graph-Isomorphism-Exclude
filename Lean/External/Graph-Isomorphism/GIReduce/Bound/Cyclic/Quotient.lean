module

public import GITheory.Bound.Cyclic.Paired
public import GITheory.Bound.Cyclic.Wreath
public import GIReduce.Bound.Cyclic.Sweep

@[expose] public section

/-!
# One ordinary quotient question followed by the cyclic tests

Use the original cover, now modulo the cyclic subgroup. The two
inputs acquire all generators of this larger denominator. A solution
in the quotient gives a list of correlated pairs using paired sifting.
-/

namespace GI.Faithful.TopQuestion

open GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d)

def denominator : List t.Source := Wreath.kerGenerators t.q (t.J.relations 1)

theorem denominator_exact : listGroup t.denominator = (t.powerTarget 1).ker :=
  Wreath.kerGenerators_exact _ _ (t.J.level 1).cover.project
    ((t.J.level 1).cover.denominator_generated.trans (t.J.level 1).cover.ker_project.symm)

theorem denominator_length :
    t.denominator.length = t.q * (t.J.cyclicLifts.length + t.J.cover.relations.length) := by
  rw [denominator,Wreath.kerGenerators_length,t.J.relations_length]

def plain : TopQuestion d where
  J := t.J.level 1
  q := t.q
  positive := t.positive
  short := t.short
  left := Adjust.enlarge t.denominator t.left
  right := Adjust.enlarge t.denominator t.right
  left_full := by
    change (t.powerTarget 1).ker ≤ listGroup (t.left.generators ++ t.denominator)
    rw [listGroup_append,t.denominator_exact]
    exact le_sup_right
  right_full := by
    change (t.powerTarget 1).ker ≤ listGroup (t.right.generators ++ t.denominator)
    rw [listGroup_append,t.denominator_exact]
    exact le_sup_right

theorem plain_empty : t.plain.J.cyclicLifts = [] := rfl

theorem plain_index : t.plain.J.subgroup.index = t.J.subgroup.index := by
  have h : t.plain.J.subgroup = ⊥ := by
    rw [TopBase.subgroup,t.plain_empty,List.map_nil]
    simp [listGroup]
  rw [h,Subgroup.index_bot]
  exact t.J.level_one

theorem plain_log : t.plain.J.logIndex = t.J.logIndex :=
  congrArg (Nat.clog 2) t.plain_index

theorem power_one_surjective : Function.Surjective (t.powerTarget 1) :=
  Wreath.map_surjective _ (t.J.level 1).cover.project_surjective

def recover (r : t.plain.Reply) : t.Pairs :=
  ⟨r.map (Adjust.liftPair t.denominator t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)),0⟩

theorem recover_exact {r : t.plain.Reply} (hr : t.plain.Exact r) :
    answers (t.recover r).answer = pairedSet (t.powerTarget 1) t.left.solutions t.right.solutions := by
  cases r with
  | none => exact (Adjust.no_pair _ _ t.denominator_exact t.left t.right
      t.power_one_surjective hr.symm).symm
  | some z =>
    exact Adjust.liftPair_exact _ _ t.denominator_exact t.left t.right
      (RightAction.ofPerm t.faithful) (List.finRange t.points)
      (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange z
      (Adjust.project_exact _ _ t.denominator_exact _ _ t.power_one_surjective z hr)

def matched {r : t.plain.Reply} (hr : t.plain.Exact r) : t.Matched where
  data := t.recover r
  valid := by
    rw [t.recover_exact hr]
    exact fun z hz => (t.mem_matching z).mpr hz.2.2

theorem matched_correct {r : t.plain.Reply} (hr : t.plain.Exact r) : (t.matched hr).Correct := by
  intro z
  rw [matched,t.recover_exact hr,t.mem_matching]
  rfl

theorem after_plain {r : t.plain.Reply} (hr : t.plain.Exact r) :
    t.Good (t.matched hr).finish := (t.matched hr).finish_good (t.matched_correct hr)

end GI.Faithful.TopQuestion
