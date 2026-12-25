module

public import GITheory.LogSquared.Positions.ConstituentFix

@[expose] public section

/-!
# Faithfulness on a constituent controls the quotient kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {N : Subgroup J} {U : Submodule E V} (h : Constituent N U)
include h

variable [N.Normal] [Finite V] (hj : Linear.Primitive J)
include hj

theorem Constituent.detect (a : J) (ha : a ∈ N)
    (he : ∀ v ∈ U, a.val v = v) : a = 1 := by
  let σ := J.subtype.comp N.subtype
  have hn : Linear.Clifford.Normalized σ J := by
    intro g b
    exact ⟨⟨_,‹N.Normal›.conj_mem b.val b.property g⟩,rfl⟩
  exact Subtype.ext (hn.detect hj U (fun b => h.stable _ b.property)
    h.nonzero ⟨a,ha⟩ he)

theorem Constituent.centralizes (g : preserver (J := J) U) (hg : g ∈ (onSpace U).ker) :
    g.val ∈ Subgroup.centralizer (N : Set J) := by
  have hf (x : V) (hx : x ∈ U) : g.val.val x = x :=
    congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨x,hx⟩ : U))
  apply Subgroup.mem_centralizer_iff.mpr
  intro a ha
  have e : g.val*a*g.val⁻¹*a⁻¹ = 1 := by
    apply h.detect hj _ (N.mul_mem (‹N.Normal›.conj_mem a ha g.val) (N.inv_mem ha))
    intro v hv
    change g.val.val (a.val (g.val.val.symm (a.val.symm v))) = v
    have hm : a.val.symm v ∈ U := h.stable _ (N.inv_mem ha) _ hv
    rw [g.val.val.symm_apply_eq.mpr (hf _ hm).symm,a.val.apply_symm_apply,hf _ hv]
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)).symm

theorem Constituent.descends (p : J →* T) (hc : Subgroup.centralizer (N : Set J) ≤ p.ker) :
    (onSpace U).ker ≤ (p.comp (preserver U).subtype).ker :=
  fun g hg => hc (h.centralizes hj g hg)

end Test

end GI.LogSquared.Positions
end

