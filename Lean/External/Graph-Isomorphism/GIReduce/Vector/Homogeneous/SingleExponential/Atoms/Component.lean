module

public import GIReduce.Vector.Homogeneous.Quartic.System.OrbitBound

@[expose] public section

/-!
# The simple component reached by a perfect atom

Take the normal closure twice, first in the quotient and then inside
the resulting minimal normal subgroup. A nonidentity element of the
second closure generates the same first closure. Its ambient conjugates
are bounded by the number of components times the size of its orbit
under automorphisms of one component.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup GI.MinimalNormal

variable {G H : Type} [Group G] [Group H] {a : G}

abbrev component (a : G) := hull (element a)

abbrev original (a : G) : component a := element (element a)

def images {T : Type} [Group T] (x : T) := Set.range (fun e : T ≃* T => e x)

theorem images_bound {T : Type} [Group T] [Finite T] (x : T) :
    Nat.card (images x) ≤ Nat.card T :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

variable [Finite G] (ha : SimpleAt a) (hp : Group.IsPerfect (hull a))

include ha hp

theorem minimal_hull : MinimalNormal (hull a) := by
  have : Nontrivial (hull a) := ⟨⟨element a,1,fun he => ha.1 (congrArg Subtype.val he)⟩⟩
  exact ((ha.spans (spans a)).resolve_left (Group.IsPerfect.not_isSolvable (hull a))).2

theorem minimal_component : MinimalNormal (component a) := by
  obtain ⟨A,hn,hm,ht⟩ := one_component hp ha
  have hle : component a ≤ A := normalClosure_le_normal (Set.singleton_subset_iff.mpr ht)
  have hne : component a ≠ ⊥ := by
    intro he
    have h := inside (element a)
    rw [show hull (element a) = ⊥ from he,mem_bot] at h
    exact ha.1 (congrArg Subtype.val h)
  have he := (hm.minimal _ inferInstance hle).resolve_left hne
  exact he.symm ▸ hm

theorem component_structure : IsSimpleGroup (component a) ∧ Group.IsPerfect (component a) := by
  have : Nontrivial (hull a) := ⟨⟨element a,1,fun he => ha.1 (congrArg Subtype.val he)⟩⟩
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := (minimal_hull ha hp).power
    (fun _ => Group.IsPerfect.not_isSolvable (hull a) inferInstance)
  obtain ⟨i,he⟩ := (factorAt_iff e _).mpr ⟨inferInstance,minimal_component ha hp⟩
  let f : component a ≃* T := ((MulEquiv.subgroupCongr he.symm).trans
    (e.symm.subgroupMap (Simple.factor T i)).symm).trans (Simple.factorEquiv T i)
  exact ⟨f.isSimpleGroup,
    Group.IsPerfect.ofSurjective (f := f.symm.toMonoidHom) f.symm.surjective⟩

theorem replace_atom (b : component a) (hne : b ≠ 1) :
    SimpleAt b.val.val ∧ hull b.val.val = hull a := by
  have := (component_structure ha hp).1
  have hu := (simple_self hne).up (inferInstance : (component a).Normal).isSubnormal
  have hv := hu.up (inferInstance : (hull a).Normal).isSubnormal
  have hle : hull b.val.val ≤ hull a :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr b.val.property)
  exact ⟨hv,((minimal_hull ha hp).minimal _ inferInstance hle).resolve_left fun he =>
    hv.1 (mem_bot.mp (he.le (inside b.val.val)))⟩

theorem conjugates_bound (π : H →* G) (b : component a) :
    Nat.card (Set.range ((conjugation π).act b.val.val)) ≤
      Nat.log 2 (Nat.card G) * Nat.card (images b) := by
  classical
  have : Nontrivial (hull a) := ⟨⟨element a,1,fun he => ha.1 (congrArg Subtype.val he)⟩⟩
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := (minimal_hull ha hp).power
    (fun _ => Group.IsPerfect.not_isSolvable (hull a) inferInstance)
  let A := component a
  let k := fun g : H => (MulAut.conjNormal (π g)⁻¹ : MulAut (hull a))
  let m := fun g => A.map (k g).toMonoidHom
  let Y := Set.range m
  have hsub : Y ⊆ Set.range (factorAt e) := by
    rintro _ ⟨g,rfl⟩
    exact (factorAt_iff e _).mpr ⟨(inferInstance : A.Normal).map _ (k g).surjective,
      (minimal_component ha hp).map_equiv (k g)⟩
  have hcard : Nat.card Y ≤ Nat.log 2 (Nat.card G) := by
    refine (Nat.card_le_card_of_injective _ (Set.inclusion_injective hsub)).trans ?_
    refine (Nat.card_le_card_of_surjective _
      (Set.rangeFactorization_surjective (f := factorAt e))).trans ?_
    exact (factor_count e).trans (Nat.log_mono_right (hull a).card_le_card_group)
  choose t ht using fun y : Y => y.property
  let f (z : Y × images b) := (k (t z.1) z.2.val.val).val
  have hcov : Set.range ((conjugation π).act b.val.val) ⊆ Set.range f := by
    rintro _ ⟨g,rfl⟩
    let y : Y := ⟨m g,g,rfl⟩
    let u : A ≃* m (t y) :=
      ((k g).subgroupMap A).trans (MulEquiv.subgroupCongr (ht y).symm)
    let v : A ≃* m (t y) := (k (t y)).subgroupMap A
    refine ⟨(y,⟨v.symm (u b),u.trans v.symm,rfl⟩),?_⟩
    change (v (v.symm (u b))).val.val = (u b).val.val
    rw [v.apply_symm_apply]
  refine (Nat.card_le_card_of_injective _ (Set.inclusion_injective hcov)).trans ?_
  refine (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))).trans ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ hcard

end GI.Vector.Homogeneous.Split.Atoms

