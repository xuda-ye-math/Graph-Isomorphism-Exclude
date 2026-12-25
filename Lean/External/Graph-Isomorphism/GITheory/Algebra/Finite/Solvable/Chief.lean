module

public import GITheory.Group.Linear.Solvable
public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Conjugation on one solvable chief section

The conjugation image on an abelian chief section is irreducible over
a prime field. Its order is polynomial in the order of the section by
the elementary solvable linear bound.
-/

namespace GI.FiniteAlgebra.Solvable

open Subgroup
open scoped IsMulCommutative GI.Linear

variable {G : Type*} [Group G]

theorem choose_section [Finite G] {A C : Subgroup G} [A.Normal] [C.Normal] (h : A < C) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, N ≤ C ∧ ChiefStep A N := by
  let s := {N : Subgroup G | N.Normal ∧ A < N ∧ N ≤ C}
  obtain ⟨N,⟨hn,ha,hc⟩,hmin⟩ := (Set.toFinite s).exists_minimal
    ⟨C,inferInstance,h,le_rfl⟩
  refine ⟨N,hn,hc,ha,?_⟩
  intro U hu h₁ h₂
  rcases h₁.eq_or_lt with he | ht
  · exact Or.inl he.symm
  exact Or.inr (le_antisymm h₂ (hmin ⟨hu,ht,h₂.trans hc⟩ h₂))

variable {A N : Subgroup G} [A.Normal] [N.Normal]

def sectionKernel (A N : Subgroup G) [A.Normal] : Subgroup G :=
  (centralizer (ChiefStep.sectionGroup A N : Set (G ⧸ A))).comap (QuotientGroup.mk' A)

omit [N.Normal] in
theorem sectionKernel_move {g : G} (hg : g ∈ sectionKernel A N) {n : G} (hn : n ∈ N) :
    g * n * g⁻¹ / n ∈ A := by
  let q := QuotientGroup.mk' A
  have hh : q n * q g = q g * q n :=
    mem_centralizer_iff.mp (Subgroup.mem_comap.mp hg) _ ⟨n,hn,rfl⟩
  apply QuotientGroup.eq_iff_div_mem.mp
  change q (g * n * g⁻¹) = q n
  rw [map_mul,map_mul,map_inv,← hh,mul_inv_cancel_right]

variable [Group.IsSolvable G]

theorem section_abelian (h : ChiefStep A N) : ⁅N,N⁆ ≤ A := by
  let _ := ChiefStep.section_normal (B := A) (U := N)
  have ha := h.section_minimal.abelian_of_solvable
  have he : ⁅N,N⁆.map (QuotientGroup.mk' A) = ⊥ := by
    rw [map_commutator,commutator_eq_bot_iff_le_centralizer,
      le_centralizer_iff_isMulCommutative]
    exact ha
  exact ((Subgroup.map_eq_bot_iff _).mp he).trans (QuotientGroup.ker_mk' A).le

variable [Finite G]

theorem minimal_index_aux {M : Subgroup G} [M.Normal] [IsMulCommutative M]
    (h : MinimalNormal M) (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive M)] :
    (centralizer (M : Set G)).index ≤ Nat.card M ^ 13 := by
  let σ := GI.Affine.representation M p
  have : Group.IsSolvable σ.range := Group.isSolvable_of_surjective σ.rangeRestrict_surjective
  have hc := GI.Linear.solvable_irreducible _ σ.range (GI.Affine.irreducible M p h).range
  rw [abelianOrder.of_solvable, Nat.card_congr (Additive.toMul (α := M))] at hc
  rw [← GI.Affine.representation_kernel M p,index_ker]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hc

theorem minimal_index {M : Subgroup G} [M.Normal] (h : MinimalNormal M) :
    (centralizer (M : Set G)).index ≤ Nat.card M ^ 13 := by
  let habel : IsMulCommutative M := h.abelian_of_solvable
  obtain ⟨p,hp,he⟩ := h.prime_exponent
  let hprime : Fact p.Prime := ⟨hp⟩
  let hmod : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,he]; rfl)
  exact minimal_index_aux h p

theorem sectionKernel_index (h : ChiefStep A N) :
    (sectionKernel A N).index ≤ A.relIndex N ^ 13 := by
  let _ := ChiefStep.section_normal (B := A) (U := N)
  have he := minimal_index h.section_minimal
  rw [sectionKernel,index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  rwa [ChiefStep.sectionGroup, ← relIndex_ker,QuotientGroup.ker_mk'] at he

end GI.FiniteAlgebra.Solvable
