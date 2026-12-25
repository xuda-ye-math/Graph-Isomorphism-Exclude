module

public import GITheory.Group.Services.Search.Dichotomy
public import GITheory.Table.Fixed.Coordinates.Orbit
public import GITheory.Group.Linear.Residual
public import GITheory.Group.Semisimple.Exceptions

@[expose] public section

/-!
# Small conjugacy orbits of atoms in a radical-free quotient

An atom lies in one simple component of its normal closure. The number
of components is logarithmic in the quotient order. Each component of a
group in GammaHat d has order at most d factorial, so we can enumerate
the conjugacy orbit even if the whole quotient is too large.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup GI.MinimalNormal

variable {G H : Type} [Group G] [Group H] {d : ℕ} {a : G}

abbrev hull (a : G) := normalClosure ({a} : Set G)

theorem inside (a : G) : a ∈ hull a :=
  subset_normalClosure (Set.mem_singleton _)

def element (a : G) : hull a := ⟨a,inside a⟩

theorem spans (a : G) : Component.Spans (element a) := by
  intro N _ hn
  apply normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr hn

variable [Finite G]

theorem minimal_of_atom (hr : RadicalFree G) (ha : SimpleAt a) :
    Group.IsPerfect (hull a) ∧ MinimalNormal (hull a) := by
  apply (ha.spans (spans a)).resolve_left
  intro hs
  exact ha.1 (mem_bot.mp ((hr _ inferInstance hs).le (inside a)))

theorem one_component (hp : Group.IsPerfect (hull a)) (ha : SimpleAt a) :
    ∃ A : Subgroup (hull a), ∃ _ : A.Normal, MinimalNormal A ∧ element a ∈ A := by
  obtain ⟨hn,A,hs,hg,hx⟩ := SimpleAt.down (g := element a) ha
  have hd := (Component.direct _ hn (spans a) hs hx).1
  have he := Subgroup.isSimpleGroup_iff.mp hg
  exact ⟨A,hd,⟨he.1,fun K hk hle => he.2 K hle (hk.subgroupOf _)⟩,hx⟩

def conjugation (π : H →* G) : RightAction H G where
  act x h := MulAut.conj (π h)⁻¹ x
  act_one x := by rw [map_one,inv_one,map_one]; rfl
  act_mul x g h := by rw [map_mul,mul_inv_rev,map_mul]; rfl

theorem orbit_bound (hp : Group.IsPerfect (hull a)) (hg : GammaHat d (hull a)) (ha : SimpleAt a)
    (π : H →* G) :
    Nat.card (Set.range ((conjugation π).act a)) ≤ Nat.log 2 (Nat.card G) * d.factorial := by
  have : Nontrivial (hull a) := ⟨⟨element a,1,fun he => ha.1 (congrArg Subtype.val he)⟩⟩
  have hm := ((ha.spans (spans a)).resolve_left
    (Group.IsPerfect.not_isSolvable (hull a))).2
  have hn : ¬ IsMulCommutative (hull a) :=
    fun _ => Group.IsPerfect.not_isSolvable (hull a) inferInstance
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := hm.power hn
  obtain ⟨A,hA,hmin,hv⟩ := one_component hp ha
  let f (z : ι × T) : G :=
    (e.symm ((Simple.factorEquiv T z.1).symm z.2).val).val
  have hsub : Set.range ((conjugation π).act a) ⊆ Set.range f := by
    rintro _ ⟨g,rfl⟩
    let k : MulAut (hull a) := MulAut.conjNormal (π g)⁻¹
    have hnk := hA.map k.toMonoidHom k.surjective
    obtain ⟨i,hi⟩ := (factorAt_iff e _).mpr ⟨hnk,hmin.map_equiv k⟩
    have hk : k (element a) ∈ factorAt e i :=
      hi.symm ▸ mem_map_of_mem k.toMonoidHom hv
    obtain ⟨x,hx,he⟩ := hk
    let z : Simple.factor T i := ⟨x,hx⟩
    refine ⟨(i,Simple.factorEquiv T i z),?_⟩
    change (e.symm ((Simple.factorEquiv T i).symm (Simple.factorEquiv T i z)).val).val =
      (k (element a)).val
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Subtype.val he
  have ht : Nat.card T ≤ d.factorial := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    let j := e.symm.toMonoidHom.comp
      ((Simple.factor T i).subtype.comp (Simple.factorEquiv T i).symm.toMonoidHom)
    have hi : Function.Injective j := e.symm.injective.comp
      ((Simple.factor T i).subtype_injective.comp (Simple.factorEquiv T i).symm.injective)
    exact (GammaHat.of_injective j hi hg).simple.card
  have hι := (factor_count e).trans (Nat.log_mono_right (hull a).card_le_card_group)
  refine (Nat.card_le_card_of_injective _ (Set.inclusion_injective hsub)).trans ?_
  refine (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))).trans ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul hι ht

end GI.Vector.Homogeneous.Split.Atoms
