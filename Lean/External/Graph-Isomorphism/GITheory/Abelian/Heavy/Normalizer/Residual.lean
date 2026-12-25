module

public import GITheory.Group.Semisimple.Components

@[expose] public section

/-!
# Order of a radical-free group by its distinct simple coordinates

The action on all minimal normal subgroups is faithful. Each factor
permutation acts on a separate fibre of the same index set.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.RadicalFree GI.Simple Subgroup

theorem automorphism_order (T : Type*) [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] : Nat.card (MulAut T) = Nat.card (Outer T) * Nat.card T := by
  have he := card_eq_card_quotient_mul_card_subgroup (inner T)
  rwa [← Nat.card_congr
    (show T ≃* inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he

theorem automorphism_power (ι T : Type*) [Finite ι] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] :
    Nat.card (MulAut (ι → T)) ≤ Nat.card (MulAut T) ^ Nat.card ι * Nat.card (Equiv.Perm ι) := by
  let q := factorPerm (ι := ι) (T := T)
  let f := fun e : FixedFactors ι T => fun i => coordinateAut i e
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply MulEquiv.ext
    intro g
    funext i
    rw [← coordinateAut_eval,← coordinateAut_eval,show coordinateAut i x = coordinateAut i y
      from congrFun he i]
  have hk := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun] at hk
  rw [← q.ker.card_mul_index,index_ker]
  exact Nat.mul_le_mul hk (card_le_card_group _)

theorem permutation_fibres {ι : Type*} [Fintype ι] (J : ι → Type*) [∀ i, Finite (J i)] :
    ∏ i, Nat.card (Equiv.Perm (J i)) ≤ Nat.card (Equiv.Perm (Σ i, J i)) := by
  rw [← Nat.card_pi]
  apply Nat.card_le_card_of_injective Equiv.sigmaCongrRight
  intro x y he
  funext i
  apply Equiv.ext
  intro j
  exact Sigma.mk.inj_iff.mp (DFunLike.congr_fun he ⟨i,j⟩) |>.2 |> eq_of_heq

theorem residual_order {Q : Type*} [Group Q] [Finite Q] [Fintype (minima Q)]
    (hr : RadicalFree Q) (P : ∀ M : minima Q, Power M) :
    Nat.card Q ≤ (∏ i : Index P, Nat.card (MulAut (simpleType P i))) *
      Nat.card (Equiv.Perm (Index P)) := by
  let f := fun x : Q => fun M => conjugation (P M).equivalence x
  have hi : Function.Injective f := by
    intro x y he
    apply inv_mul_eq_one.mp
    apply hr.separate P
    intro M
    rw [map_mul,map_inv,inv_mul_eq_one]
    exact congrFun he M
  have hu := Nat.card_le_card_of_injective f hi
  rw [Nat.card_pi] at hu
  apply hu.trans
  apply le_trans (Finset.prod_le_prod (fun M _ => automorphism_power (P M).index (P M).T))
  rw [Finset.prod_mul_distrib,Fintype.prod_sigma]
  refine Nat.mul_le_mul ?_ (permutation_fibres (fun M => (P M).index))
  apply Finset.prod_le_prod
  intro M _
  change Nat.card (MulAut (P M).T) ^ Nat.card (P M).index ≤
    ∏ _ : (P M).index, Nat.card (MulAut (P M).T)
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]

end GI.Abelian.Heavy.Normalizer
