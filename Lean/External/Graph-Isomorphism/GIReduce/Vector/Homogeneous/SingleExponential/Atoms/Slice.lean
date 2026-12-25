module

public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Component
public import GITheory.Group.Services.Search.Quotient

@[expose] public section

/-!
# Presenting the component of an atom in a permutation quotient

For each normal closure the new root list consists of the normal
generators followed by the old denominator. Restriction keeps the
original ordered permutation domain. Applying this operation twice
presents the simple component with the original kernel.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup GI.MinimalNormal

structure Slice (H G X : Type) [Group H] [Group G] where
  D : Domain H X
  π : H →* G
  onto : Function.Surjective π
  s : List H
  full : listGroup s = ⊤
  t : List H
  ker : listGroup t = π.ker
  a : H

namespace Slice

variable {G H X : Type} [Group G] [Group H] (u : Slice H G X)

abbrev value := u.π u.a
abbrev source := (hull u.value).comap u.π
abbrev insideMap := u.π.subgroupComap (hull u.value)

theorem inside_onto : Function.Surjective u.insideMap :=
  u.π.subgroupComap_surjective _ u.onto

theorem lower : listGroup u.t ≤ u.source := u.ker.le.trans (u.π.ker_le_comap _)

theorem lower_eq : listGroup (liftList u.source u.t u.lower) = u.insideMap.ker := by
  rw [liftList_eq,u.ker]
  ext x
  change u.π x.val ∈ (⊥ : Subgroup G) ↔ u.insideMap x ∈ (⊥ : Subgroup (hull u.value))
  rw [mem_bot,mem_bot]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

variable [Fintype X] [DecidableEq X] [DecidableEq H]

abbrev roots := u.D.normal u.s [u.a] ++ u.t

theorem roots_eq : listGroup u.roots = u.source := by
  rw [roots,listGroup_append,u.ker,← comap_map_eq,u.D.normal_eq u.full,
    map_normalClosure _ _ u.onto]
  simp [source,hull,value]

abbrev descend : Slice u.source (hull u.value) X where
  D := u.D.restrict u.source
  π := u.insideMap
  onto := u.inside_onto
  s := fullList u.source u.roots u.roots_eq
  full := fullList_eq _ _ _
  t := liftList u.source u.t u.lower
  ker := u.lower_eq
  a := ⟨u.a,inside u.value⟩

abbrev piece := u.descend.descend

variable (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))

omit [DecidableEq X] [DecidableEq H] in
include u in
theorem finite : Finite G :=
  let _ : Finite H := Finite.of_injective _ u.D.faithful
  Finite.of_surjective _ u.onto

omit [DecidableEq X] [DecidableEq H] in
theorem simple (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value)) :
    IsSimpleGroup (component u.value) := by
  have := u.finite
  exact (component_structure ha hp).1

omit [DecidableEq X] [DecidableEq H] in
theorem perfect (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value)) :
    Group.IsPerfect (component u.value) := by
  have := u.finite
  exact (component_structure ha hp).2

def exposed (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value)) :
    Exposure u.piece.π (Fintype.card X) :=
  let _ : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  u.piece.D.expose u.piece.s u.piece.full u.piece.π u.piece.onto u.piece.t u.piece.ker

theorem exposed_simple : IsSimpleGroup (u.exposed ha hp).A := by
  have : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  obtain ⟨e,_⟩ := (u.exposed ha hp).simple
  exact e.isSimpleGroup

theorem exposed_perfect : Group.IsPerfect (u.exposed ha hp).A := by
  have : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  have : Group.IsPerfect (hull u.descend.value) := u.perfect ha hp
  obtain ⟨e,_⟩ := (u.exposed ha hp).simple
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

end Slice

end GI.Vector.Homogeneous.Split.Atoms

