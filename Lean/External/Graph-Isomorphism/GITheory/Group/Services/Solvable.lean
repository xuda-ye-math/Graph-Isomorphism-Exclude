module

public import GITheory.Group.Services.SolvableStep

@[expose] public section

/-!
# Solvable subgroups from an arbitrary chief series

Lift from the trivial quotient down through the series. Every abelian
layer is free. The product of the nonabelian factor orders bounds
the final index.
-/

namespace GI.ChiefSeries

open ChiefStep

variable {G : Type*} [Group G] {U : Subgroup G}

/-- Product of the nonabelian chief factor orders, with multiplicity. -/
noncomputable def cost : {U : Subgroup G} → ChiefSeries G U → ℕ
  | _, .bot => 1
  | _, @step _ _ B U _ _ rest _ => rest.cost * price B U

theorem lift_solvable [Finite G] (c : ChiefSeries G U) :
    ∀ [_hu : U.Normal] (P : Subgroup G), U ≤ P → Group.IsSolvable (sectionGroup U P) →
    ∃ D : Subgroup G, D ≤ P ∧ Group.IsSolvable D ∧ D.index ≤ c.cost * P.index := by
  induction c with
  | bot =>
    intro _ P _ hs
    have hi : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup G)) :=
      (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _)
    exact ⟨P, le_rfl, Group.isSolvable_of_isSolvable_injective
      ((QuotientGroup.mk' (⊥ : Subgroup G)).subgroupMap_injective P hi), (one_mul _).symm.le⟩
  | @step B U _ _ rest h ih =>
    intro _ P hle hsolP
    obtain ⟨L, hb, hl, hs, hi⟩ := h.solvable_step P hle
    obtain ⟨D, hd, hsol, hind⟩ := ih L hb hs
    refine ⟨D, hd.trans hl, hsol, hind.trans ?_⟩
    rw [cost, mul_assoc]
    exact Nat.mul_le_mul_left _ hi

theorem exists_solvable [Finite G] (c : ChiefSeries G ⊤) :
    ∃ D : Subgroup G, Group.IsSolvable D ∧ D.index ≤ c.cost := by
  have ht : Group.IsSolvable (sectionGroup (⊤ : Subgroup G) ⊤) := by
    have he : sectionGroup (⊤ : Subgroup G) ⊤ = ⊥ := (Subgroup.map_eq_bot_iff _).mpr
      (QuotientGroup.ker_mk' _).symm.le
    rw [he]
    infer_instance
  obtain ⟨D, _, hs, hi⟩ := c.lift_solvable ⊤ le_rfl ht
  rw [Subgroup.index_top, mul_one] at hi
  exact ⟨D, hs, hi⟩

end GI.ChiefSeries
