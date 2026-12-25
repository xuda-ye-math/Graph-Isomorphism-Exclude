module

public import GITheory.LogSquared.Positions.MixedOrder
public import GITheory.Position.Bound

@[expose] public section

/-!
# Separating the kernel on the fixed positions from their residual image
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I D : Type} [Group G] [Fintype I] [Fintype D] (A : Named G I)
    (L : Named G D) {s r : ℕ}

theorem in_kernel {H : Subgroup G} (h : H ≤ A.kernel) : A.movement H = 0 := by
  refine Finset.sum_eq_zero fun i hi => (trivial_iff _ H).mpr fun x hx => ?_
  exact (Test.ker_iff _ _).mp ((iInf_le_of_le i (iInf_le _ hi) :
    A.kernel ≤ (A.action i).vectors.toPerm.ker) (h hx))

theorem kernel_on (F : Subgroup G) :
    (A.onGroup F.subtype).kernel ≤ ((QuotientGroup.mk' A.kernel).comp F.subtype).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply (QuotientGroup.eq_one_iff x.val).mpr
  apply mem_iInf.mpr
  intro i
  apply mem_iInf.mpr
  intro hi
  exact mem_iInf.mp (mem_iInf.mp hx i) hi

theorem decompose [Finite G] (N : Subgroup G) [N.Normal] (u : CompositionChain G)
    (v : CompositionChain (G ⧸ N)) (w : CompositionChain N) :
    u.beta = v.beta * w.beta := by
  apply Nat.eq_of_mul_eq_mul_right (abelianOrder.pos G)
  rw [beta_mul_abelianOrder,abelianOrder.quotient N,mul_comm (abelianOrder N),
    mul_mul_mul_comm,beta_mul_abelianOrder,beta_mul_abelianOrder,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup N]


open Upper RadicalFree
variable [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] [Finite G]
    (main : CFSG) (hr : 1 < r) (hs : 0 < s) (hw : ∀ i, A.width i ≤ r)
    (hl : ∀ i, finrank (L.E i) (L.V i) ≤ 2^s) (ho : L.Observed s)
    (hg : A.SplitGap L r s)

include main hr hs hw hl ho hg

theorem split_image (u : CompositionChain (G ⧸ A.kernel)) :
    u.beta ≤ 2^(fixedRate*(A.dimensions + L.dimensions)) := by
  let p := QuotientGroup.mk' A.kernel
  obtain ⟨F,hF,hk⟩ := small_cover (QuotientGroup.mk'_surjective A.kernel)
  have : Group.IsSolvable (A.onGroup F.subtype).kernel :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective (A.kernel_on F))
  have : ∀ i, Finite ((A.onGroup F.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  have : ∀ i, Finite ((L.onGroup F.subtype).E i) := fun i => inferInstanceAs (Finite (L.E i))
  obtain ⟨v⟩ := CompositionChain.exists_for F
  rw [← Supplement.beta (p.comp F.subtype) hF v u]
  exact split_beta (A.onGroup F.subtype) (L.onGroup F.subtype) main hr hs hw hl
    (Observed.subgroup L ho F) (SplitGap.subgroup A L hg F) v

end Named

end GI.LogSquared.Positions
end

