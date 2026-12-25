module

public import GIReduce.Bound.Ordinary.Elementary.Tariff

@[expose] public section

/-!
# Normal elementary steps through a solvable section

Build the series from below with the existing normal-subgroup
search. A solvability premise is needed only on the indicated
section. The ambient cover and the group above the specified
upper slice need not be solvable.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer
open scoped IsMulCommutative

variable {d : ℕ} {J : TopBase d} {B T U : Slice J}

inductive Series (U : Slice J) : Slice J → Type where
  | done {B : Slice J} (he : B.group = U.group) : Series U B
  | next {B : Slice J} (w : B.Found U) (v : B.VectorLayer w.upper)
      (tail : Series U w.upper) : Series U B

namespace Series

theorem above (hs : Group.IsSolvable (B.factor U)) (h : B.group ≤ T.group) :
    Group.IsSolvable (T.factor U) := by
  let f := B.passage T h
  have e : (B.factor U).map f = T.factor U := by
    change (U.group.map B.cover.project).map f = _
    rw [Subgroup.map_map]
    rfl
  rw [← e]
  exact Group.isSolvable_of_surjective (f.subgroupMap_surjective _)

theorem vector (hs : Group.IsSolvable (B.factor U)) (w : B.Found U) :
    B.VectorLayer w.upper := by
  apply B.vectorLayer w.upper w.strict
  rcases w.classified with ⟨ha,_⟩|⟨hp,_⟩
  · exact ha
  have h : B.factor w.upper ≤ B.factor U := Subgroup.map_mono w.small
  have := B.nontrivial w.upper w.strict
  let e := Subgroup.subgroupOfEquivOfLe h
  have ht := Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact (Group.IsPerfect.not_isSolvable (B.factor w.upper) ht).elim

def build (B U : Slice J) (h : B.group ≤ U.group) (hs : Group.IsSolvable (B.factor U)) :
    Series U B := by
  letI := U.leTest B
  if he : U.group ≤ B.group then exact .done (le_antisymm h he)
  else
    let w := B.search U (lt_of_le_not_ge h he)
    exact .next w (vector hs w) (build w.upper U w.small (above hs w.strict.le))
termination_by U.rank - B.rank
decreasing_by
  change U.rank - w.upper.rank < U.rank - B.rank
  have hl := B.rank_mono _ w.strict
  have hu := B.rank_mono U (w.strict.trans_le w.small)
  omega

def abelian (B U : Slice J) (h : B.group ≤ U.group) (ha : IsMulCommutative (B.factor U)) :
    Series U B :=
  build B U h inferInstance

def rounds : {B : Slice J} → Series U B → ℕ
  | _,.done _ => 0
  | _,.next _ _ tail => tail.rounds+1

def visits : {B : Slice J} → Series U B → ℕ
  | _,.done _ => 0
  | _,.next w _ tail => tail.visits+w.visits

theorem length (s : Series U B) : s.rounds + B.rank ≤ U.rank := by
  induction s with
  | done he => rw [rounds,Nat.zero_add,Slice.rank,he]; exact le_rfl
  | @next B w _ tail ih =>
    rw [rounds]
    have := B.rank_mono _ w.strict
    omega

theorem search (s : Series U B) : s.visits ≤ s.rounds * U.rank := by
  induction s with
  | done => exact Nat.zero_le _
  | next w _ tail ih =>
    rw [visits,rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.le_add_right _ _).trans w.bound)

end Series
end GI.Faithful.Ordinary.Elementary
