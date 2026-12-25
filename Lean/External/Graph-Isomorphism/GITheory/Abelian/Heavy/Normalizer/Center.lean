module

public import GITheory.Abelian.Heavy.Normalizer.Faithful
public import GITheory.Group.Height.Mass

@[expose] public section

/-!
# Center charges without an outer order hypothesis

A normal abelian subgroup centralizes itself. The strict dual
inequality therefore bounds its order by the number of vectors.
The center of any normal subgroup is such an abelian subgroup.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup
open scoped GI.Linear

variable {K F V : Type} [Group K] [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {σ : K →* (V ≃ₗ[F] V)}

theorem abelian_normal (hf : Function.Injective σ) (hi : Irreducible σ)
    (N : Subgroup K) [N.Normal] [ha : IsMulCommutative N] :
    Nat.card N ≤ Nat.card V := by
  have : Finite K := Finite.of_injective _ hf
  by_contra! hl
  have hc := card_le_of_le (le_centralizer_iff_isMulCommutative.mpr ha)
  exact (hl.trans_le hc).not_ge (faithful_dual hf hi N hl).le

theorem normal_center (hf : Function.Injective σ) (hi : Irreducible σ)
    (E : Subgroup K) [E.Normal] :
    Nat.card (center E) ≤ Nat.card V := by
  let Z := (center E).map E.subtype
  have : IsMulCommutative Z :=
    (E.subtype.subgroupMap_surjective (center E)).isMulCommutative
  have he := abelian_normal hf hi Z
  rwa [show Z = _ from rfl,card_map_of_injective E.subtype_injective] at he

theorem center_mass [Finite K] (hf : Function.Injective σ) (hi : Irreducible σ)
    (E : Subgroup K) [E.Normal] :
    mass (center E) ≤ Nat.log 2 (Nat.card V) :=
  (mass.le_log _).trans (Nat.log_mono_right (normal_center hf hi E))

end GI.Abelian.Heavy.Normalizer
