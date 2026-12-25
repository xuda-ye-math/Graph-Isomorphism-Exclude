module

public import GITheory.Group.Linear.Local
public import GITheory.Group.Abelian.Permutation

@[expose] public section

/-!
# Abelian composition factors across linear systems of imprimitivity

The kernel on the summands is a subdirect product of normal subgroups
of the local images. The cost of the permutation action on the summands
is at most four to the number of summands minus one.
-/

namespace GI.Linear

namespace Blocks

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ} (B : Blocks H t)

theorem ker_le (i : Fin t) : B.perm.ker ≤ B.fixer i := by
  intro g hg
  change B.perm g i = i
  rw [MonoidHom.mem_ker.mp hg]
  rfl

def onKer (i : Fin t) : B.perm.ker →* (B.space i ≃ₗ[K] B.space i) :=
  (B.restrict i).comp (Subgroup.inclusion (B.ker_le i))

theorem separates (g : B.perm.ker) (hg : ∀ i, B.onKer i g = 1) : g = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := B.sum.surjective x
  change g.val.val (∑ i, (y i).val) = ∑ i, (y i).val
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : B.space i => a.val)
    (congrArg (fun a : B.space i ≃ₗ[K] B.space i => a (y i)) (hg i))

variable [Finite V]

theorem onKer_le (i : Fin t) :
    abelianOrder (B.onKer i).range ≤ abelianOrder (B.restrict i).range := by
  have he : (B.onKer i).range =
      ((B.restrict i).comp (B.perm.ker.subgroupOf (B.fixer i)).subtype).range := by
    rw [onKer,MonoidHom.range_comp,MonoidHom.range_comp,Subgroup.subtype_range,
      Subgroup.inclusion_range]
  rw [he]
  exact abelianOrder.image_normal _ _

theorem ker_le_product :
    abelianOrder B.perm.ker ≤ ∏ i, abelianOrder (B.restrict i).range := by
  have h := abelianOrder.subdirect Finset.univ B.onKer (fun g hg =>
    B.separates g (fun i => hg i (Finset.mem_univ _)))
  exact h.trans (Finset.prod_le_prod (fun i _ => B.onKer_le i))

theorem product_nonempty {z c : ℕ} (hz : 4 ≤ z) (ht : 1 ≤ t)
    (hl : ∀ i, z * abelianOrder (B.restrict i).range ≤ (Nat.card (B.space i))^c) :
    z * abelianOrder H ≤ (Nat.card V)^c := by
  have hp := abelianOrder.permutation B.perm.range
  rw [Nat.card_fin] at hp
  rw [abelianOrder.kernel B.perm]
  calc
    _ ≤ z * ((∏ i, abelianOrder (B.restrict i).range) * z^(t-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul B.ker_le_product
        (hp.trans (Nat.pow_le_pow_left hz _)))
    _ = ∏ i, z * abelianOrder (B.restrict i).range := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← mul_assoc,mul_right_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ t)]
    _ ≤ ∏ i, (Nat.card (B.space i))^c := Finset.prod_le_prod (fun i _ => hl i)
    _ = _ := by rw [Finset.prod_pow,← B.card]

theorem product {z c : ℕ} (hz : 4 ≤ z) (ht : 2 ≤ t)
    (hl : ∀ i, z * abelianOrder (B.restrict i).range ≤ (Nat.card (B.space i))^c) :
    z * abelianOrder H ≤ (Nat.card V)^c :=
  B.product_nonempty hz (by omega) hl

end Blocks

universe u

def PrimitiveBound (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)), Primitive H →
      4 * abelianOrder H ≤ (Nat.card V)^c

theorem irreducible_product {K : Type*} [Field K] {z c : ℕ} (hz : 4 ≤ z)
    (base : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Finite V]
      (H : Subgroup (V ≃ₗ[K] V)), Primitive H → z * abelianOrder H ≤ (Nat.card V)^c)
    (V : Type u) [AddCommGroup V] [Module K V] [Finite V]
    (H : Subgroup (V ≃ₗ[K] V)) (hi : Irreducible H.subtype) :
    z * abelianOrder H ≤ (Nat.card V)^c := by
  classical
  by_cases h : ∀ t, 2 ≤ t → IsEmpty (Blocks H t)
  · exact base V H ⟨hi,h⟩
  push Not at h
  obtain ⟨t,ht,⟨B⟩⟩ := h
  apply B.product hz ht
  intro i
  have := B.smaller ht i
  exact irreducible_product hz base (B.space i) (B.restrict i).range (B.irreducible i hi).range
termination_by Nat.card V

theorem PrimitiveBound.irreducible {c : ℕ} (h : PrimitiveBound.{u} c) : AbelianBound.{u} c := by
  intro p _ V _ _ _ H hi
  have hp := irreducible_product (le_refl 4) (h p) V H hi
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hp

end GI.Linear
