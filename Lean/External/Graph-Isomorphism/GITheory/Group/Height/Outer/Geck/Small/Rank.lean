module

public import GITheory.Group.Height.Outer.Geck.Small.Count

@[expose] public section

/-!
# Counting Weyl representatives by the rank

Knowing the image of each simple root determines a Weyl element.
Indeed the quotient of two elements with the same images sends all
simple roots to positive roots and hence fixes the positive chamber.
This replaces the exponent given by the total root count in the
Weyl factor of the split order bound by the rank.
-/

namespace GI.Geck.Bruhat

open RootPairing Subgroup

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem weyl_base_injective (b : P.Base) :
    Function.Injective (fun (w : P.weylGroup) (i : b.support) => P.weylGroupToPerm w i) := by
  intro w v h
  apply inv_mul_eq_one.mp
  apply weyl_eq_one_of_simple_pos b
  intro i
  have hi : P.weylGroupToPerm w i = P.weylGroupToPerm v i := congrFun h i
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,← hi,← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply]
  exact Base.isPos_of_mem_support i.property

theorem weyl_order_rank (b : P.Base) :
    Nat.card P.weylGroup ≤ Nat.card ι ^ b.support.card := by
  have h := Nat.card_le_card_of_injective _ (weyl_base_injective b)
  rwa [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥b.support),Fintype.card_coe] at h

theorem monomial_order_rank (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    Nat.card (monomial b K) ≤ Nat.card K ^ Nat.card ι * Nat.card ι ^ b.support.card := by
  let r := weylHom b K
  have hker : r.ker = (diagonal b K).subgroupOf (monomial b K) := by
    ext g
    exact (mem_diagonal_iff g).symm
  have hk : Nat.card r.ker ≤ Nat.card K ^ Nat.card ι := by
    rw [hker,Nat.card_congr (subgroupOfEquivOfLe (diagonal_le_monomial b K)).toEquiv]
    exact split_torus_order s K
  rw [← r.ker.card_mul_index,Subgroup.index_ker,MonoidHom.range_eq_top.mpr
    (weylHom_surjective b K),Nat.card_congr (Subgroup.topEquiv.toEquiv)]
  exact Nat.mul_le_mul hk (weyl_order_rank b)

omit [Fintype ι] in
private theorem order_of_cells {G : Type*} [Group G] [Finite G] (D : Datum G ι) (hc : D.Cells) :
    Nat.card G ≤ Nat.card D.U * Nat.card D.N * Nat.card D.U := by
  let f : (D.U × D.N) × D.U → G := fun t => t.1.1.val * t.1.2.val * t.2.val
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨u,hu,n,hn,v,hv,he⟩ := hc g
    exact ⟨((⟨u,hu⟩,⟨n,hn⟩),⟨v,hv⟩),he.symm⟩
  have h := Nat.card_le_card_of_surjective _ hf
  rwa [Nat.card_prod,Nat.card_prod] at h

theorem split_order_rank (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    Nat.card (group b K) ≤ Nat.card K ^ (2 * Nat.card ι) * Nat.card ι ^ b.support.card := by
  let _ := split_group_finite b K
  let D := splitDatum b K
  let R := D.restrict (group b K) (split_N_le b K)
  have hl := D.restrict_laws (split_bruhat b K) (group b K) (split_N_le b K) (split_X_le b K)
  have hg := D.restrict_generated (group b K) (split_N_le b K) (split_X_le b K)
    (split_generated b K)
  have hu : Nat.card R.U ≤ Nat.card K ^ Nat.card {i // b.IsPos i} := by
    rw [show R.U = _ from D.restrict_U _ (split_N_le b K) (split_X_le b K),
      Nat.card_congr (subgroupOfEquivOfLe (D.U_le _ (split_X_le b K))).toEquiv]
    have hi := Nat.card_le_card_of_injective _ (upperMap_injective b K)
    rwa [Nat.card_fun] at hi
  have hn : Nat.card R.N ≤ Nat.card K ^ Nat.card ι * Nat.card ι ^ b.support.card := by
    rw [show R.N = _ from D.restrict_N _ (split_N_le b K),
      Nat.card_congr (subgroupOfEquivOfLe (split_N_le b K)).toEquiv]
    exact monomial_order_rank s K
  refine (order_of_cells R (R.cells hl hg)).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul hu hn) hu).trans ?_)
  rw [show 2 * Nat.card ι = Nat.card {i // b.IsPos i} + Nat.card ι +
      Nat.card {i // b.IsPos i} by have := positive_card_twice b; omega,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem split_order_of_rank (s : Coloring b) {K : Type*} [Field K] [Finite K] {q n : ℕ}
    (hk : Nat.card K ≤ q) (hi : Nat.card ι ≤ n) :
    Nat.card (group b K) ≤ q ^ (2*n) * n^b.support.card := by
  have hq : 0 < q := Nat.card_pos.trans_le hk
  exact (split_order_rank s K).trans (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ hi)))
    (Nat.pow_le_pow_left hi _))

end GI.Geck.Bruhat
