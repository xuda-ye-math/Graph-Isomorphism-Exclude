module

public import GITheory.Algebra.Finite.Solvable.Primitive
public import GITheory.Group.Linear.Orbit.Transitive
public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# Grouping permuted summands by a primitive block action

For a maximal proper partition of a transitive system, the kernel has
index at most the fourteenth power of the number of blocks. The sums
inside individual blocks still span and are invariant under this one
kernel. Each such sum uses at most its share of the ambient dimension.
-/

namespace GI.FiniteAlgebra.Solvable

open Module
open scoped GI.Linear

variable {F V G I : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
    [FiniteDimensional F V]

theorem sup_rank [Fintype I] (W : I → Submodule F V) :
    finrank F (⨆ i, W i : Submodule F V) ≤ ∑ i, finrank F (W i) := by
  classical
  let L : (∀ i, W i) →ₗ[F] V := {
    toFun v := ∑ i, (v i).val
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum] }
  have hL : (⨆ i, W i) ≤ L.range := by
    apply iSup_le
    intro i v hv
    let z : ∀ i, W i := Pi.single i ⟨v,hv⟩
    refine ⟨z,?_⟩
    change ∑ j, (z j).val = v
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hji
      dsimp [z]
      rw [Pi.single_eq_of_ne hji]
      rfl)]
    dsimp [z]
    rw [Pi.single_eq_same]
  exact (Submodule.finrank_mono hL).trans
    (L.finrank_range_le.trans_eq (Module.finrank_pi_fintype F))

theorem primitive_kernel [Finite I] [Group.IsSolvable G] {π : RightAction G I}
    (hp : π.Primitive) : π.toPerm.ker.index ≤ Nat.card I ^ 14 := by
  have := hp.nontrivial
  have : Group.IsSolvable π.toPerm.range :=
    Group.isSolvable_of_surjective π.toPerm.rangeRestrict_surjective
  rw [Subgroup.index_ker]
  exact hp.range.solvable_polynomial (by
    rw [RightAction.toPerm_ofPerm]
    exact Subtype.val_injective)

variable [Fintype I] (W : I → Submodule F V) {π : RightAction G I} {r : Setoid I}

abbrev Fiber (b : Quotient r) := {i // Quotient.mk r i = b}

def blockSpace (b : Quotient r) : Submodule F V := ⨆ i : Fiber b, W i.val

omit [FiniteDimensional F V] [Fintype I] in
theorem blockSpace_spans (hs : (⨆ i, W i) = ⊤) :
    (⨆ b : Quotient r, blockSpace W b) = ⊤ := by
  apply top_unique
  rw [← hs]
  exact iSup_le fun i => le_iSup_of_le (Quotient.mk r i)
    (le_iSup_of_le (⟨i,rfl⟩ : Fiber (Quotient.mk r i)) le_rfl)

omit [FiniteDimensional F V] [Fintype I] in
theorem blockSpace_preserve (hr : π.Invariant r) (b : Quotient r)
    {g : G} (hg : g ∈ (π.onBlocks r hr).toPerm.ker) {T : End F V}
    (hm : ∀ i, (W i).map T ≤ W (π.act i g)) :
    (blockSpace W b).map T ≤ blockSpace W b := by
  rw [blockSpace,Submodule.map_iSup]
  refine iSup_le fun i => (hm i.val).trans ?_
  exact le_iSup_of_le (⟨π.act i.val g,(Quotient.sound
    ((RightAction.block_kernel hr g).mp hg i.val)).trans i.property⟩ : Fiber b) le_rfl

theorem blockSpace_rank (ht : π.Transitive) (hr : π.Invariant r)
    (he : ∀ i j, finrank F (W i) = finrank F (W j))
    (hd : (∑ i, finrank F (W i)) ≤ finrank F V) (b : Quotient r) :
    Nat.card (Quotient r) * finrank F (blockSpace W b) ≤ finrank F V := by
  classical
  let _ := Fintype.ofFinite (Quotient r)
  have hc : Nat.card (Quotient r) * Nat.card (Fiber b) = Nat.card I := by
    calc
      _ = ∑ _ : Quotient r, Nat.card (Fiber b) := by simp [Nat.card_eq_fintype_card]
      _ = ∑ c : Quotient r, Nat.card (Fiber c) :=
        Finset.sum_congr rfl fun c _ => ht.equal_blocks hr b c
      _ = Nat.card I := by
        rw [← Nat.card_sigma]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))
  have hu := sup_rank (fun i : Fiber b => W i.val)
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  calc
    _ = Nat.card (Quotient r) * (Nat.card (Fiber b) * finrank F (W b.out)) := by
      congr 1
      rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun _ _ => he _ _
    _ = Nat.card I * finrank F (W b.out) := by rw [← mul_assoc,hc]
    _ = ∑ i, finrank F (W i) := by
      rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun _ _ => he _ _
    _ ≤ _ := hd

end GI.FiniteAlgebra.Solvable
