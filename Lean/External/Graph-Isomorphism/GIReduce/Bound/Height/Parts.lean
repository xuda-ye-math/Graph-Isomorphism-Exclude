module

public import GIReduce.Bound.Height.Schedule

@[expose] public section

/-!
# Generator lists for the two-stage split of the last residual

Restrict the original cover to the computed witness, then apply the
layer algorithm. Each result is returned as a normal subgroup of
the original cover, with the entire original denominator.
-/

namespace GI.Height.Compute.Run

open Service Subgroup Function Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] [Finite H] {π : G →* H} {n : ℕ}
    (r : Run π n) (hπ : Surjective π)

def projection : r.witness.group →* terminal H where
  toFun x := ⟨π x.val,r.witness_group.le x.property⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' x y := Subtype.ext (map_mul π x.val y.val)

include hπ in
theorem projection_onto : Surjective r.projection := by
  intro y
  obtain ⟨x,hx⟩ := hπ y.val
  exact ⟨⟨x,r.witness_group.ge (show π x ∈ terminal H from hx.symm ▸ y.property)⟩,
    Subtype.ext hx⟩

theorem projection_kernel : r.projection.ker = π.ker.subgroupOf r.witness.group := by
  ext g
  exact ⟨fun h => MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h)),
    fun h => MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp h))⟩

def roots := fullList r.witness.group r.witness.gens r.witness.generated

theorem roots_eq : listGroup r.roots = ⊤ := fullList_eq _ _ _

theorem roots_length : r.roots.length ≤ n ^ 2 := by
  rw [roots,fullList,liftList_length]
  exact r.witness.short

theorem denominator_le : π.ker ≤ r.witness.group :=
  (π.ker_le_comap _).trans r.witness_group.ge

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (t : Run π (Fintype.card X)) (D : Domain G X) (k : List G)
    (hk : listGroup k = π.ker) (b : Option Bool)

def low : Node t.witness.group (Fintype.card X) where
  group := π.ker.subgroupOf t.witness.group
  normal := inferInstance
  gens := (D.restrict t.witness.group).reduce
    ((fullList π.ker k hk).map (inclusion t.denominator_le))
  generated := by
    rw [Domain.reduce_eq,listGroup_map,fullList_eq,Subgroup.map_top,inclusion_range]
  short := Domain.reduce_bound _ _

noncomputable def partList :=
  (scheduled (D.restrict t.witness.group) t.roots t.roots_eq (t.low D k hk) b).map
    t.witness.group.subtype

theorem part_length : (t.partList D k hk b).length ≤ Fintype.card X ^ 2 := by
  rw [partList,List.length_map]
  exact scheduled_length _ _ _ _ _

include hπ in
theorem part_eq : listGroup (t.partList D k hk b) = (part H b).comap π := by
  rw [partList,listGroup_map,scheduled_eq _ _ _ _ _ _ (t.projection_onto hπ) t.projection_kernel.symm
    (terminal_layer H)]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_map_of_mem _ (show t.projection x ∈ piece (terminal H) b from hx)
  intro x hx
  have hm : x ∈ t.witness.group := t.witness_group.ge (part_le _ _ hx)
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨⟨x,hm⟩,?_,rfl⟩
  have h : y = t.projection ⟨x,hm⟩ := Subtype.ext he
  change t.projection ⟨x,hm⟩ ∈ piece (terminal H) b
  exact h ▸ hy

noncomputable def partNode : Node G (Fintype.card X) where
  group := listGroup (t.partList D k hk b)
  normal := by rw [t.part_eq hπ]; infer_instance
  gens := t.partList D k hk b
  generated := rfl
  short := t.part_length _ _ _ _

end GI.Height.Compute.Run

