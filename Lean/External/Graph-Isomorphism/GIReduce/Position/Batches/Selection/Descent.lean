module

public import GIReduce.Position.Batches.Selection.FlagSearch
public import GIReduce.Position.Batches.Domain

@[expose] public section

/-!
# One solvable-subgroup descent from a wreath presentation

At the current generator group, compute the terminal derived subgroup.
A nontrivial terminal group is perfect and therefore admits a flag.
The procedure produces a strict descent whose output list is compressed
to the square of the original faithful degree.
-/

namespace GI.Position.Batches.Domain

open Selection WreathAction

universe u v
variable {S : Type u} {G X : Type v} {P : Type*}
  [Group S] [Group G] [Fintype X] [Fintype P]
  [DecidableEq S] [DecidableEq G] [DecidableEq X] [DecidableEq P]
  {w : S →* Wreath G X} (R : Domain w P)
  (hw : Function.Injective w) (xs : List X) (hx : ∀ x, x ∈ xs)
  {t : ℕ} (hl : ∀ x, Nat.card (localMap w x).range ≤ 2^t)
  (s : List S)

def isSolvable : Bool :=
  NormalList.solvable (R.action.comap (listGroup s).subtype) R.points (internal s)

omit [Fintype X] [DecidableEq G] [DecidableEq X] in
theorem isSolvable_iff : R.isSolvable s ↔ Group.IsSolvable (listGroup s) :=
  NormalList.solvable_correct _ _ _ (restricted_faithful _ _ R.injective)
    R.complete (internal_generated s)

def step (hn : ¬ R.isSolvable s) : Step (listGroup s) (Nat.card P * Nat.card P) :=
  let _ : Finite S := Finite.of_injective _ R.injective
  let H := listGroup s
  let ρ := R.action.comap H.subtype
  have hρ : Function.Injective ρ.toPerm := restricted_faithful _ _ R.injective
  let n := Fintype.card P * Fintype.card P
  have hc : Nat.card H ≤ 2^n := by
    simpa only [Nat.card_eq_fintype_card (α := P)] using card_le_degree_pow ρ hρ
  let js := NormalList.derived ρ R.points (internal s) n
  let J := listGroup js
  have he : J = Subgroup.derivedSeries H n :=
    NormalList.derived_correct _ _ _ hρ R.complete (internal_generated _) _
  let _ : J.Normal := he.symm ▸ Subgroup.derivedSeries_normal H n
  let _ : Group.IsPerfect J := by
    rw [Subgroup.isPerfect_iff,he,← Subgroup.derivedSeries_succ,derivedSeries_stable hc _ (Nat.le_succ n)]
  let _ : Nontrivial J := (Subgroup.nontrivial_iff_ne_bot _).mpr
    (fun hb => hn ((R.isSolvable_iff s).mpr ((isSolvable_iff_at_bound hc).mpr (he.symm.trans hb))))
  let i := H.subtype.comp J.subtype
  let cap := max (2^(97 * Fintype.card X)) (2^t)
  let D : Supplied J cap := flagSearch w i (internal js) (internal_generated js) xs hx hw
    (H.subtype_injective.comp J.subtype_injective) (ρ.comap J.subtype) R.points
    (restricted_faithful _ _ hρ) R.complete (by rw [Nat.card_eq_fintype_card]; exact le_max_left _ _)
    (fun x => (hl x).trans (le_max_right _ _))
  D.assemble ρ R.points hρ R.complete (internal s) (internal_generated s)
    (internal js) (internal_generated js)

def next (hn : ¬ R.isSolvable s) :=
  (R.step hw xs hx hl s hn).gens.map (listGroup s).subtype

theorem next_length (hn : ¬ R.isSolvable s) :
    (R.next hw xs hx hl s hn).length ≤ Nat.card P * Nat.card P := by
  rw [next,List.length_map]
  exact (R.step hw xs hx hl s hn).length

theorem next_smaller (hn : ¬ R.isSolvable s) :
    2 * Nat.card (listGroup (R.next hw xs hx hl s hn)) ≤ Nat.card (listGroup s) := by
  let _ : Finite S := Finite.of_injective _ R.injective
  rw [next,listGroup_map,Subgroup.card_map_of_injective (listGroup s).subtype_injective,
    ← Subgroup.card_top (G := listGroup s)]
  exact subgroup_doubles (lt_top_iff_ne_top.mpr (R.step hw xs hx hl s hn).proper)

theorem next_bound (hn : ¬ R.isSolvable s) {T : Type u} [Group T] [Finite T] (q : S →* T) :
    abelianOrder ((listGroup s).map q) ≤
      abelianOrder ((listGroup (R.next hw xs hx hl s hn)).map q) := by
  have h := (R.step hw xs hx hl s hn).preserves (q.comp (listGroup s).subtype)
  rw [MonoidHom.range_comp,Subgroup.subtype_range,← Subgroup.map_map] at h
  rw [next,listGroup_map]
  exact h

end GI.Position.Batches.Domain
