module

public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Computing maps between permutation quotients

A generator image is supplied as a lift in the target cover. Correctness
requires the promised homomorphism only in the proofs. The algorithms
receive the two permutation lists, the denominator lists and the paired
generators, without a section or a membership service.
-/

namespace GI.Cover

variable {X Y : Type*} [Fintype X] [Fintype Y] (c : Cover X) (d : Cover Y)

/-- Faithful action of the permutation cover, before taking the quotient. -/
def action : RightAction c.group X := RightAction.ofPerm c.group.subtype

theorem action_faithful : Function.Injective c.action.toPerm := by
  rw [action, RightAction.toPerm_ofPerm]
  exact c.group.subtype_injective

variable [DecidableEq X] [DecidableEq Y] (xs : List X) (ys : List Y)
  (pairs : List (c.group × d.group))

def kernelList : List c.group :=
  Paired.kernelList c.action d.action xs ys (c.mapGenerators d pairs)

def imageList : List d.group :=
  Paired.imageList (c.mapGenerators d pairs)

def mapLift (y : d.group) : c.group :=
  Paired.lift c.action d.action xs ys (c.mapGenerators d pairs) y

def pullList (t : List d.group) : List c.group :=
  Paired.pullList c.action d.action xs ys (c.mapGenerators d pairs) t

omit [DecidableEq X] [DecidableEq Y] in
theorem mapGenerators_length : (c.mapGenerators d pairs).length =
    pairs.length + (c.relations.length + d.relations.length) := by
  simp [mapGenerators, productGenerators]

variable (φ : c.denote →* d.denote)
  (hfst : pairs.map Prod.fst = c.generators)
  (hp : ∀ p ∈ pairs, φ (c.project p.1) = d.project p.2)
  (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)

include hfst hp in
omit [DecidableEq X] [DecidableEq Y] in
theorem imageList_correct : LiftSpec d (listGroup (c.imageList d pairs)) φ.range := by
  rw [LiftSpec.iff_comap, imageList, Paired.imageList_correct _
    (c.mapGenerators_correct d φ pairs hfst hp), MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr c.project_surjective, ← MonoidHom.range_eq_map]

include hx hy

theorem kernelList_length :
    (c.kernelList d xs ys pairs).length ≤
      pairs.length + (c.relations.length + d.relations.length) +
        (ys.length + xs.length) * (Fintype.card X + Fintype.card Y) := by
  rw [← mapGenerators_length]
  exact Paired.kernelList_length _ _ _ _ hx hy c.action_faithful d.action_faithful _

theorem pullList_length (t : List d.group) :
    (c.pullList d xs ys pairs t).length ≤
      t.length + (pairs.length + (c.relations.length + d.relations.length) +
        (ys.length + xs.length) * (Fintype.card X + Fintype.card Y)) := by
  rw [pullList, Paired.pullList, List.length_append, List.length_map]
  exact Nat.add_le_add_left (c.kernelList_length d xs ys pairs hx hy) _

include hfst hp

theorem kernelList_correct : LiftSpec c (listGroup (c.kernelList d xs ys pairs)) φ.ker := by
  rw [LiftSpec.iff_comap, MonoidHom.comap_ker]
  exact Paired.kernelList_correct _ _ _ _ hx hy c.action_faithful d.action_faithful _
    (c.mapGenerators_correct d φ pairs hfst hp)

theorem mapLift_correct (y : d.group) (h : d.project y ∈ φ.range) :
    φ (c.project (c.mapLift d xs ys pairs y)) = d.project y := by
  have hh : d.project y ∈ (φ.comp c.project).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr c.project_surjective,
      ← MonoidHom.range_eq_map]
    exact h
  exact Paired.lift_correct _ _ _ _ hx hy c.action_faithful d.action_faithful _
    (c.mapGenerators_correct d φ pairs hfst hp) y hh

theorem pullList_correct (t : List d.group) (ht : ∀ y ∈ t, d.project y ∈ φ.range) :
    LiftSpec c (listGroup (c.pullList d xs ys pairs t))
      ((listGroup (t.map d.project)).comap φ) := by
  have hh : ∀ y ∈ t, d.project y ∈ (φ.comp c.project).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr c.project_surjective,
      ← MonoidHom.range_eq_map]
    exact ht
  rw [LiftSpec.iff_comap]
  exact Paired.pullList_correct _ _ _ _ hx hy c.action_faithful d.action_faithful _
    (c.mapGenerators_correct d φ pairs hfst hp) t hh

end GI.Cover
