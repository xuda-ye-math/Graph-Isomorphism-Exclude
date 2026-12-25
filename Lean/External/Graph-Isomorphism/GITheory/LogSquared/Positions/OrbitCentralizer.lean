module

public import GITheory.LogSquared.Positions.RetainTuple

@[expose] public section

/-!
# Fixing one full component orbit forces centralization
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
open GI.Linear
variable {E V I : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)}

namespace Pieces
variable (D : Pieces J I)

open Subgroup

theorem orbit_centralizer (i : I) {v : V} (hv : v ≠ 0) (g : J)
    (hk : g ∈ D.perm.ker) (hg : ∀ a ∈ D.part i, g.val (a.val v) = a.val v) :
    g ∈ centralizer (D.part i : Set J) := by
  apply mem_centralizer_iff.mpr
  intro a ha
  have hx := D.move g i a ha
  rw [MonoidHom.mem_ker.mp hk,Equiv.Perm.one_apply] at hx
  symm
  apply mul_inv_eq_iff_eq_mul.mp
  apply Linear.op_injective
  apply sub_eq_zero.mp
  by_contra he
  obtain ⟨b,hb,hne⟩ := D.live ((D.ringAt i).sub_mem (Scalar.mem _ hx) (Scalar.mem _ ha)) he hv
  apply hne
  change g.val (a.val (g.val.symm (b.val v))) - a.val (b.val v) = 0
  rw [g.val.symm_apply_eq.mpr (hg b hb).symm]
  exact sub_eq_zero.mpr (hg (a*b) ((D.part i).mul_mem ha hb))

theorem orbit_of_reps (i : I) (v : V) {S : Type} (f : S → J)
    (h : ∀ a ∈ D.part i, ∃ s, a * (f s)⁻¹ ∈ center J)
    (g : J) (hg : ∀ s, g.val ((f s).val v) = (f s).val v) :
    ∀ a ∈ D.part i, g.val (a.val v) = a.val v := by
  intro a ha
  obtain ⟨s,hs⟩ := h a ha
  let z := a * (f s)⁻¹
  have he : a = z * f s := (inv_mul_cancel_right _ _).symm
  have hz : g*z = z*g := mem_center_iff.mp hs g
  rw [he]
  change (g*z).val ((f s).val v) = _
  rw [hz]
  exact congrArg z.val (hg s)

end Pieces
end Test

end GI.LogSquared.Positions
end

