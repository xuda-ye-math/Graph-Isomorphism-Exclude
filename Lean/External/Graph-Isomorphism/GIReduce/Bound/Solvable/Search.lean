module

public import GIReduce.Bound.Solvable.Cut
public import GIReduce.Bound.Prime.Search

@[expose] public section

/-!
# Refining the normal search by the action test

The ordinary classified search and the stable-derived cut share
one recursion. Every failed probe lowers the upper endpoint of the
interval. The resulting search therefore uses at most the square of
the permutation degree in probes.
-/

namespace GI.Faithful.Layer

open ChiefStep

variable {d cap : ℕ} {J : TopBase d}

namespace Slice

variable (B U : Slice J)

inductive Status
  | solvable (h : SolvableSection B.group U.group)
  | remaining (h : B.NoSolvable U)

structure Selected where
  node : B.Found U
  action : B.Status node.upper

def Selected.pull {M : Slice J} (hu : M.group < U.group) (z : B.Selected M) : B.Selected U :=
  ⟨⟨z.node.upper,z.node.strict,z.node.small.trans hu.le,z.node.classified,z.node.visits+1,
    by have := z.node.bound; have := M.rank_mono U hu; omega⟩,z.action⟩

def select (U : Slice J) (h : B.group < U.group) : B.Selected U :=
  match B.decide U h with
  | .split M hl hu => Selected.pull B U hu (select M hl)
  | .accept hc =>
    let M := B.cut U
    letI := M.leTest B
    letI := U.leTest M
    let z : B.Found U := ⟨U,h,le_rfl,hc,1,by have := B.rank_mono U h; omega⟩
    if hl : M.group ≤ B.group then ⟨z,.solvable ((B.cut_iff U).mp hl)⟩
    else if hu : U.group ≤ M.group then ⟨z,.remaining ((B.noSolvable_iff U h.le).mpr hu)⟩
    else
      Selected.pull B U (lt_of_le_not_ge (B.upper U h.le) hu)
        (select M (lt_of_le_not_ge (B.lower U) hl))
termination_by U.rank
decreasing_by
  · exact M.rank_mono U hu
  exact M.rank_mono U (lt_of_le_not_ge (B.upper U h.le) hu)

theorem selected_bound (h : B.group < U.group) :
    (B.select U h).node.visits ≤ J.degree^2 :=
  (Nat.le_add_right _ _).trans ((B.select U h).node.bound.trans U.rank_bound)

end Slice

def Barrier.NoSolvable (w : Barrier J cap) := (Slice.start J).NoSolvable w.upper

namespace Barrier

variable (w : Barrier J cap) (hw : w.NoSolvable)
include hw

theorem no_prime : w.NoPrime := fun M hm hl hh hp => hw M hm hl hh (section_of_prime hp)

theorem not_solvable : ¬ Group.IsSolvable J.cover.denote := by
  intro hs
  let _ := section_normal (B := J.cover.denominator) (U := w.upper.group)
  exact hw J.cover.denominator J.cover.normal le_rfl w.strict
    (solvableAction_of_solvable (sectionGroup J.cover.denominator w.upper.group))

theorem nonsolvable_image :
    let _ := section_normal (B := J.cover.denominator) (U := w.upper.group)
    ¬ SolvableAction (sectionGroup J.cover.denominator w.upper.group) :=
  hw _ _ le_rfl w.strict

theorem generated : J.cover.denominator ⊔ ⁅(tail J).group,w.upper.group⁆ = w.upper.group :=
  le_antisymm ((Slice.start J).upper w.upper w.strict.le)
    (((Slice.start J).noSolvable_iff w.upper w.strict.le).mp hw)

end Barrier
end GI.Faithful.Layer
