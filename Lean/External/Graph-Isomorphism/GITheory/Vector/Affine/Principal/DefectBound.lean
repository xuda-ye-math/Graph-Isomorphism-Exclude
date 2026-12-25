module

public import GITheory.Vector.Affine.Principal.Defect
public import GITheory.Group.Abelian.PrimitiveOrder

@[expose] public section

/-!
# The cost of lifting conjugation from a projective image

After fixing the induced automorphism, at most |M| possibilities remain,
by independence of the discrepancy characters. For perfect M there is
only one possibility.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open scoped commutatorElement

variable (J : Subgroup G) [J.Normal]

theorem layerAction_le : (ρ.layerAction J).ker ≤ (ρ.onProjected J).ker := by
  intro g hg
  apply (ρ.onProjected_ker _ _).mpr
  intro u hu
  have ht := (ρ.layerAction_left _ _).mp hg u hu
  have hx : ρ.left ⁅g,u⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact ht
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement,ρ.central_iff,hx]
  exact fun x => by rw [one_mul,mul_one]

theorem defect_separates (g k : (ρ.onProjected J).ker)
    (h : ρ.defect g = ρ.defect k) : ρ.layerAction J g.val = ρ.layerAction J k.val := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,ρ.layerAction_left]
  intro u hu
  have he : ρ.discrepancy g ⟨u,hu⟩ = ρ.discrepancy k ⟨u,hu⟩ := by
    rw [← ρ.defect_apply,← ρ.defect_apply,h]
  have hm : ρ.left ⁅g.val,u⁆ = ρ.left ⁅k.val,u⁆ :=
    LinearEquiv.ext fun v => LinearMap.congr_fun (congrArg Subtype.val he) v
  rw [map_mul,map_inv]
  symm
  apply GI.Vector.Affine.Slots.commute_difference
  rw [← commutatorElement_inv,← commutatorElement_inv (ρ.left g.val) (ρ.left u),
    ← map_commutatorElement,← map_commutatorElement,hm]

variable (he : IsField (ρ.intertwiners ⊤))

include he in
theorem defect_bound [Finite G] :
    (ρ.layerAction J).ker.relIndex (ρ.onProjected J).ker ≤ Nat.card (ρ.projected J).range := by
  classical
  let _ := he.toField
  let M := (ρ.projected J).range
  have : Finite M := Finite.of_surjective _ (ρ.projected J).rangeRestrict_surjective
  let _ := Fintype.ofFinite M
  let f := (ρ.layerAction J).comp (ρ.onProjected J).ker.subtype
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let _ := Fintype.ofFinite f.range
  choose r hr using f.rangeRestrict_surjective
  let y (x : f.range) := (Units.coeHom _).comp (ρ.defect (r x))
  have hi : Function.Injective y := by
    intro a b h
    have hd : ρ.defect (r a) = ρ.defect (r b) :=
      MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun h x)
    rw [← hr a,← hr b]
    exact Subtype.ext (ρ.defect_separates J _ _ hd)
  have hl := ((linearIndependent_monoidHom M (ρ.intertwiners ⊤)).comp y hi).fintype_card_le_finrank
  rw [finrank_pi] at hl
  change f.ker.index ≤ Nat.card M
  rwa [Subgroup.index_ker,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

include he in
theorem layerAction_bound [Finite G] :
    Nat.card (ρ.layerAction J).range ≤
      Nat.card (ρ.projected J).range ^ (Nat.log 2 (Nat.card (ρ.projected J).range) + 1) := by
  have : Finite (ρ.projected J).range :=
    Finite.of_surjective _ (ρ.projected J).rangeRestrict_surjective
  rw [← Subgroup.index_ker,← Subgroup.relIndex_mul_index (ρ.layerAction_le J),
    Subgroup.index_ker,pow_succ']
  exact Nat.mul_le_mul (ρ.defect_bound J he)
    ((Subgroup.card_le_card_group _).trans (GI.automorphism_count _))

include he in
theorem layerAction_perfect [Group.IsPerfect (ρ.projected J).range] :
    (ρ.layerAction J).ker = (ρ.onProjected J).ker := by
  let _ := he.toField
  have ht (g : (ρ.onProjected J).ker) : ρ.defect g = 1 := by
    have hk : commutator (ρ.projected J).range ≤ (ρ.defect g).ker := by
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
    rw [Group.IsPerfect.commutator_eq_top] at hk
    exact MonoidHom.ext fun x => hk (Subgroup.mem_top x)
  refine le_antisymm (ρ.layerAction_le J) (fun g hg => ?_)
  exact (ρ.defect_separates J ⟨g,hg⟩ 1 ((ht _).trans (ht _).symm)).trans
    (map_one (ρ.layerAction J))

end GI.FiniteAlgebra.LinearRight
