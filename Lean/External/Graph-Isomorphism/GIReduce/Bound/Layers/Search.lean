module

public import GIReduce.Bound.Layers.Atom

@[expose] public section

/-!
# Descent to a classified normal section

Between B and U try the preimage of the derived subgroup, then
normally generate by one simple subnormal element. Every unfinished
case strictly decreases the logarithmic rank of the upper subgroup.
The output includes the number of visited search nodes.
-/

namespace GI.Faithful.Layer.Slice

open GI.ChiefStep

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def derived : Slice J :=
  let l := NormalList.commutators U.gens U.gens
  ofList J (B.group ⊔ ⁅U.group,U.group⁆)
    (B.gens ++ J.domain.normal J.cover.generators l) (by
      have : (listGroup U.gens).Normal := U.generated.symm ▸ U.normal
      rw [listGroup_append,B.generated,J.domain.normal_eq J.cover.generated,
        NormalList.commutators_generate,U.generated])

theorem derived_low : B.group ≤ (B.derived U).group := le_sup_left

theorem derived_high (h : B.group ≤ U.group) : (B.derived U).group ≤ U.group :=
  sup_le h (Subgroup.commutator_le_self _)

theorem abelian (hl : (B.derived U).group ≤ B.group) :
    IsMulCommutative (B.factor U) := by
  let q := QuotientGroup.mk' B.group
  have hle : ⁅U.group,U.group⁆ ≤ B.group := le_sup_right.trans hl
  have he := (Subgroup.map_eq_bot_iff (f := q) _).mpr
    (hle.trans (QuotientGroup.ker_mk' _).ge)
  rw [Subgroup.map_commutator,Subgroup.commutator_eq_bot_iff_le_centralizer] at he
  exact isMulCommutative_iff.mpr fun a b =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp (he b.property) _ a.property)

theorem perfect (hu : U.group ≤ (B.derived U).group) :
    Group.IsPerfect (B.factor U) := by
  let q := QuotientGroup.mk' B.group
  have he := Subgroup.map_mono (f := q) hu
  have hb : B.group.map q = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge
  change U.group.map q ≤ (B.group ⊔ ⁅U.group,U.group⁆).map q at he
  rw [Subgroup.map_sup,hb,bot_sup_eq,Subgroup.map_commutator] at he
  exact Subgroup.isPerfect_iff.mpr (le_antisymm (Subgroup.commutator_le_self _) he)

def Classified : Prop :=
  let _ := section_normal (B := B.group) (U := U.group)
  Kind (B.factor U)

inductive Decision
  | accept (h : B.Classified U)
  | split (M : Slice J) (low : B.group < M.group) (high : M.group < U.group)

def useAtom (h : B.group < U.group)
    (ht : IsMulCommutative (B.factor U) ∨ Group.IsPerfect (B.factor U)) : B.Decision U := by
  let x := B.pick U h
  let M := B.grow x.val.val
  letI := U.leTest M
  if hh : U.group ≤ M.group then
    let _ := section_normal (B := B.group) (U := U.group)
    exact .accept (classify _ x.property (B.spans U _ hh) ht)
  else
    exact .split M (lt_of_le_not_ge (B.le_grow _) (fun he =>
      B.outside U _ x.property (he (B.mem_grow _))))
      (lt_of_le_not_ge (B.grow_le h.le x.val.property) hh)

def decide (h : B.group < U.group) : B.Decision U := by
  let M := B.derived U
  letI := M.leTest B
  letI := U.leTest M
  if hl : M.group ≤ B.group then exact B.useAtom U h (Or.inl (B.abelian U hl))
  else if hh : U.group ≤ M.group then exact B.useAtom U h (Or.inr (B.perfect U hh))
  else
    exact .split M (lt_of_le_not_ge (B.derived_low U) hl)
      (lt_of_le_not_ge (B.derived_high U h.le) hh)

structure Found where
  upper : Slice J
  strict : B.group < upper.group
  small : upper.group ≤ U.group
  classified : B.Classified upper
  visits : ℕ
  bound : visits + B.rank ≤ U.rank

def search (U : Slice J) (h : B.group < U.group) : B.Found U :=
  match B.decide U h with
  | .accept he => ⟨U,h,le_rfl,he,1,by have := B.rank_mono U h; omega⟩
  | .split M hl hu =>
    let z := search M hl
    ⟨z.upper,z.strict,z.small.trans hu.le,z.classified,z.visits+1,by
      have := z.bound
      have := M.rank_mono U hu
      omega⟩
termination_by U.rank
decreasing_by exact M.rank_mono U hu

end GI.Faithful.Layer.Slice
