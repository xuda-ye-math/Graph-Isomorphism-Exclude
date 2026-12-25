module

public import GIReduce.Abelian.Heavy.Central.Kernel
public import GITheory.Abelian.Heavy.Central.Separation

@[expose] public section

/-!
# Exactness of the displayed centralizer

Centralizing modulo the supplied denominator fixes the simple projections.
The reverse implication follows from the accepted subgroup test, since
its preimage acts nontrivially on at least one simple quotient.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Fintype X] [DecidableEq X] [DecidableEq G]
  (F : Board G X) {π : G →* K} {E : Subgroup K}

theorem centralizer_le (hA : F.A = π.ker) (hW : F.W = E.comap π) :
    (centralizer (E : Set K)).comap π ≤ F.marked.ker := by
  intro g hg
  rw [MonoidHom.mem_ker, F.marked_iff]
  intro i w
  have hc := mem_centralizer_iff.mp (mem_comap.mp hg) _ (mem_comap.mp (hW.le w.property))
  have hk : MulAut.conjNormal g w * w⁻¹ ∈ ((QuotientGroup.mk' F.A).comp F.W.subtype).ker := by
    rw [F.kernel_iff, hA, MonoidHom.mem_ker]
    change π (g * w.val * g⁻¹ * w.val⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact hc.symm
  have he := MonoidHom.mem_ker.mp (F.factors.covers i hk)
  rwa [map_mul, map_inv, mul_inv_eq_one] at he

variable [Finite K] [E.Normal]

theorem centralizer_eq (onto : Surjective π) (hA : F.A = π.ker) (hW : F.W = E.comap π)
    (accept : Accept E) : F.marked.ker = (centralizer (E : Set K)).comap π := by
  apply accept.centralizer_preimage onto (F.centralizer_le hA hW)
  intro hall
  obtain ⟨T, _, _, _, q, hq, hk⟩ := accept.simple_lift onto hW
  have hle : ((QuotientGroup.mk' F.A).comp F.W.subtype).ker ≤ q.ker := by
    intro w hw
    apply hk
    rwa [F.kernel_iff, hA] at hw
  obtain ⟨i, _⟩ := F.factors.find q hq hle
  obtain ⟨t, ht⟩ := exists_ne (1 : F.Atom i)
  obtain ⟨w, rfl⟩ := F.factors.onto i t
  exact ht ((F.inner_iff w).mp (MonoidHom.mem_ker.mp (hall (hW.le w.property))) i)

theorem center_eq (onto : Surjective π) (hA : F.A = π.ker) (hW : F.W = E.comap π)
    (accept : Accept E) : F.W ⊓ F.marked.ker = ((center E).map E.subtype).comap π := by
  rw [F.centralizer_eq onto hA hW accept, center_preimage, hW]

end GI.Abelian.Heavy.Compute.Central.Board
