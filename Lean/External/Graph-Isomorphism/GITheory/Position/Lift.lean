module

public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# A single normal lift for marking a composition step

For a finite group mapping onto a perfect group choose a minimal normal
subgroup that maps onto it. Every normal subgroup of this lift which
still surjects equals the whole lift. Intersecting its conjugates in the
original group proves this even when the subgroup itself is normal only
in the lift.
-/

namespace GI.Position

variable {G T : Type*} [Group G] [Group T]

structure Lift (p : G →* T) where
  J : Subgroup G
  normal : J.Normal
  onto : J.map p = ⊤
  minimal : ∀ K : Subgroup G, K.Normal → K.map p = ⊤ → K ≤ J → J ≤ K

attribute [instance] Lift.normal

variable {p : G →* T}

theorem exists_lift [Finite G] (hp : Function.Surjective p) : Nonempty (Lift p) := by
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.Normal ∧ K.map p = ⊤}
  have hs : s.Nonempty := ⟨⊤, inferInstance, Subgroup.map_top_of_surjective p hp⟩
  obtain ⟨J, ⟨hn, ho⟩, hm⟩ := (Set.toFinite s).exists_minimal hs
  exact ⟨J, hn, ho, fun _ h1 h2 => hm ⟨h1,h2⟩⟩

namespace Lift

variable (L : Lift p)

abbrev proj : L.J →* T := p.comp L.J.subtype

theorem surjective : Function.Surjective L.proj := by
  rw [← MonoidHom.range_eq_top, proj, MonoidHom.range_comp, L.J.subtype_range, L.onto]

theorem conjugate_surjective (K : Subgroup L.J) (ho : K.map L.proj = ⊤) (g : G) :
    (K.comap (MulAut.conjNormal g).toMonoidHom).map L.proj = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨x, hx, he⟩ := (show p g * t * (p g)⁻¹ ∈ K.map L.proj from ho.symm ▸ Subgroup.mem_top _)
  refine ⟨(MulAut.conjNormal g)⁻¹ x, ?_, ?_⟩
  · change (MulAut.conjNormal g) ((MulAut.conjNormal g)⁻¹ x) ∈ K
    rw [MulAut.apply_inv_self]
    exact hx
  · change p (↑((MulAut.conjNormal g)⁻¹ x) : G) = t
    change p (x.val) = _ at he
    rw [← map_inv, MulAut.conjNormal_apply, map_mul, map_mul, map_inv, he]
    group

theorem core_eq (K : Subgroup L.J) :
    ((K.map L.J.subtype).normalCore).subgroupOf L.J =
      ⨅ g : G, K.comap (MulAut.conjNormal g).toMonoidHom := by
  rw [Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.subgroupOf, Subgroup.comap_iInf]
  congr 1
  funext g
  apply Subgroup.ext
  intro x
  change (↑(MulAut.conjNormal g x) : G) ∈ K.map L.J.subtype ↔ MulAut.conjNormal g x ∈ K
  exact (show MulAut.conjNormal g x ∈ (K.map L.J.subtype).comap L.J.subtype ↔ _ by
    rw [Subgroup.comap_map_eq_self_of_injective L.J.subtype_injective])

variable [Finite G] [Group.IsPerfect T]

theorem rigid (K : Subgroup L.J) [hn : K.Normal] (ho : K.map L.proj = ⊤) : K = ⊤ := by
  let C := (K.map L.J.subtype).normalCore
  have hc : C ≤ L.J := (K.map L.J.subtype).normalCore_le.trans (Subgroup.map_subtype_le K)
  have hm : (C.subgroupOf L.J).map L.proj = ⊤ := by
    rw [show C.subgroupOf L.J = _ from L.core_eq K]
    simpa only [Set.mem_univ, iInf_true] using
      Simple.normal_images L.proj L.surjective
        (fun g : G => K.comap (MulAut.conjNormal g).toMonoidHom) Set.univ (Set.finite_univ)
        (fun _ _ => hn.comap _) (fun g _ => L.conjugate_surjective K ho g)
  rw [proj, ← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hc] at hm
  have he := L.minimal C (K.map L.J.subtype).normalCore_normal hm hc
  apply Subgroup.map_injective L.J.subtype_injective
  rw [Subgroup.map_top, L.J.subtype_range]
  exact le_antisymm (Subgroup.map_subtype_le K) (he.trans (K.map L.J.subtype).normalCore_le)

theorem perfect : Group.IsPerfect L.J := by
  refine ⟨L.rigid (commutator L.J) ?_⟩
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ L.surjective,
    ← commutator_def, Group.IsPerfect.commutator_eq_top]

end Lift
end GI.Position
