module

public import GITheory.Group.Simple.Reduction
public import GITheory.Position.Lift

@[expose] public section

/-!
# Comparing minimal normal lifts in different subgroups

Suppose two subgroups have full image in a perfect quotient. If each
minimal normal lift lies inside the other's subgroup, the lifts
normalize each other. Their intersection still maps onto the whole
quotient. Rigidity within the lifts then forces equality.
-/

namespace GI.Simple

variable {G T : Type*} [Group G] [Group T]

theorem commutator_le_normalized {A B : Subgroup G}
    (h : A ≤ Subgroup.normalizer (B : Set G)) : ⁅A, B⁆ ≤ B :=
  Subgroup.commutator_le.mpr fun _ hx _ hy =>
    B.mul_mem (Subgroup.le_normalizer_iff.mp h _ hx _ hy) (B.inv_mem hy)

namespace LocalLift

open Position

variable {p : G →* T} {A B : Subgroup G} (L : Lift (p.comp A.subtype))

abbrev ambient : Subgroup G := L.J.map A.subtype

theorem le : ambient L ≤ A := Subgroup.map_subtype_le _

theorem onto : (ambient L).map p = ⊤ := by
  rw [ambient, Subgroup.map_map, L.onto]

theorem normalized : A ≤ Subgroup.normalizer (ambient L : Set G) := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer (le L)).mp
  rw [Subgroup.subgroupOf, ambient, Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
  exact L.normal

variable [Finite G] [Group.IsPerfect T]

theorem absorb (K : Subgroup G) (hn : ambient L ≤ Subgroup.normalizer (K : Set G))
    (ho : (K ⊓ ambient L).map p = ⊤) : ambient L ≤ K := by
  let i := A.subtype.comp L.J.subtype
  let D := K.comap i
  have hi : i.range = ambient L := by
    rw [MonoidHom.range_comp, Subgroup.subtype_range]
  have hd : D.Normal := by
    constructor
    intro x hx y
    change i _ ∈ K
    rw [map_mul,map_mul,map_inv]
    exact Subgroup.le_normalizer_iff.mp hn _ (hi.le (show i y ∈ i.range from ⟨y,rfl⟩)) _ hx
  have he : D.map L.proj = ⊤ := by
    change D.map (p.comp i) = _
    rw [← Subgroup.map_map, Subgroup.map_comap_eq,hi,inf_comm,ho]
  have ht := L.rigid D he
  rw [← hi]
  rintro _ ⟨x,rfl⟩
  exact show x ∈ D from ht.symm ▸ Subgroup.mem_top x

theorem agree (R : Lift (p.comp B.subtype)) (hl : ambient L ≤ B) (hr : ambient R ≤ A) :
    ambient L = ambient R := by
  have h1 := hl.trans (normalized R)
  have h2 := hr.trans (normalized L)
  have hs : (ambient L ⊓ ambient R).map p = ⊤ := by
    have he := Subgroup.map_mono (f := p)
      (le_inf (show ⁅ambient L, ambient R⁆ ≤ ambient L from by
        rw [Subgroup.commutator_comm]; exact commutator_le_normalized h2)
        (commutator_le_normalized h1))
    rw [Subgroup.map_commutator, onto, onto, ← commutator_def,
      Group.IsPerfect.commutator_eq_top] at he
    exact top_unique he
  exact le_antisymm (absorb L _ h1 (by rw [inf_comm]; exact hs)) (absorb R _ h2 hs)

omit [Finite G] in
theorem kernel_dichotomy [IsSimpleGroup T] {U : Type*} [Group U] (f : A →* U)
    (hp : Function.Surjective (p.comp A.subtype)) :
    f.ker ≤ (p.comp A.subtype).ker ∨ L.J ≤ f.ker := by
  rcases (f.normal_ker.map _ hp).eq_bot_or_eq_top with hb | ht
  · exact Or.inl ((Subgroup.map_eq_bot_iff _).mp hb)
  · exact Or.inr ((L.minimal (L.J ⊓ f.ker) inferInstance
      (map_inf _ _ _ L.onto ht) inf_le_left).trans inf_le_right)

end LocalLift

end GI.Simple
