module

public import GITheory.Vector.Selection.Movement

@[expose] public section

/-!
# Restricting the orbit count to a single vertex of the hierarchy

At most one copy of the local orbit is needed for each possible new
location of the parent. This is the index of its ambient stabilizer,
even when the current subgroup is intransitive.
-/

noncomputable section

namespace GI.Selection

variable {G X : Type*} [Group G] [Finite G] (ρ : RightAction G X) (K T : Subgroup G) (x : X)

theorem volume_stabilizer :
    volume ρ K x ≤ T.index * volume (ρ.comap T.subtype) (K.comap T.subtype) x := by
  choose g hg hmove using fun z : images ρ K x => (mem_images _ _ _ _).mp z.property
  let tag (z : images ρ K x) : G ⧸ T := QuotientGroup.mk (g z)⁻¹
  let R := Set.range tag
  choose p hp using fun z : R => z.property
  let code (z : images ρ K x) : R := ⟨tag z,z,rfl⟩
  let r (z : R) := g (p z)
  have hT (z : images ρ K x) : g z*(r (code z))⁻¹ ∈ T := by
    rw [← inv_inv (g z)]
    exact QuotientGroup.eq.mp (show tag z = tag (p (code z)) from (hp (code z)).symm)
  have hK (z : images ρ K x) : g z*(r (code z))⁻¹ ∈ K :=
    K.mul_mem (hg _) (K.inv_mem (hg _))
  let f : images ρ K x → R × images (ρ.comap T.subtype) (K.comap T.subtype) x :=
    fun z => (code z,⟨_,(mem_images _ _ _ _).mpr ⟨⟨_,hT z⟩,hK z,rfl⟩⟩)
  have hf : Function.Injective f := by
    intro u v h
    have hc : code u = code v := congrArg Prod.fst h
    have he : ρ.act x (g u*(r (code u))⁻¹) = ρ.act x (g v*(r (code v))⁻¹) :=
      congrArg (fun z => z.2.val) h
    rw [hc,ρ.act_mul,ρ.act_mul,hmove,hmove] at he
    exact Subtype.ext ((ρ.actEquiv _).injective he)
  have h := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ (by rw [Subgroup.index_eq_card]; exact Nat.card_le_card_of_injective _ Subtype.val_injective))

open Tables.Subset

omit [Finite G] in
theorem volume_under (B F : Finset X) (hF : F ⊆ B)
    (hb : ∀ g ∈ K, (action ρ).act B g = B) : volume (action ρ) K F ≤ 2^B.card := by
  have h : images (action ρ) K F ⊆ (B.powerset : Set (Finset X)) := by
    rintro _ ⟨g,rfl⟩
    refine Finset.mem_powerset.mpr ?_
    conv_rhs => rw [← hb _ g.property]
    intro i hi
    obtain ⟨u,hu,rfl⟩ := (mem_act ρ).mp hi
    exact act_mem ρ (hF hu) g.val
  have hi := Nat.card_le_card_of_injective _ (Set.inclusion_injective h)
  change _ ≤ Nat.card B.powerset at hi
  rwa [Nat.card_eq_fintype_card (α := ↥B.powerset),Fintype.card_coe,Finset.card_powerset] at hi

end GI.Selection
