module

public import GIReduce.LogSquared.Coordinates.Isometries

@[expose] public section

/-! # Polar fourth-power lines in the inherited vector order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)
variable {K : Type} [Field K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

def orthogonal (main : GI.CFSG) (A : Matrix (Fin n) (Fin n) F) (hn : 20 ≤ n)
    (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) (w : CoverTable F)
    (l : Dual (ZMod p) F) (hl : l 1 = 1) : Output Q := by
  let _ := formEq D.spans
  let r := (w.rows.product w.rows).filter fun a => decide (a ≠ 0)
  have ha (a : F × F) (h : a ≠ 0) : a ∈ r := by
    rcases a with ⟨a,b⟩
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨w.all a,w.all b⟩,decide_eq_true h⟩
  have hb (a : F × F) (h : a ∈ r) : a ≠ 0 := of_decide_eq_true (List.mem_filter.mp h).2
  let S := PlaneScan.ordered (quadratic A) (rows w (Equiv.refl (Fin n)))
    (full w (Equiv.refl (Fin n))) hr
  let q := QuotientGroup.mk' (Subgroup.center (matrixOmega (value A)))
  let π := e.toMonoidHom.comp q
  have hk : π.ker = Subgroup.center (matrixOmega (value A)) := by
    ext g
    change e (q g) = 1 ↔ _
    rw [← map_one e,e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  let f := π.comp (omegaCoords A).toMonoidHom
  have hs : Function.Surjective f :=
    e.surjective.comp ((QuotientGroup.mk'_surjective _).comp (omegaCoords A).surjective)
  have hm : 20 ≤ finrank F (Fin n → F) := by rwa [finrank_pi,Fintype.card_fin]
  exact ⟨_, Polar.polar_fourth f hJ Q l r S D.forms (D.vectors.map (Dual.eval E X)) D.generators main
    (prime_ne (E := E) p hp) hr hm hs (pull_center π hk.le _ (omegaCoords A).injective)
    (inner_pull hi hs).inner hd hl ha hb D.separates
    (D.spans.image (Dual.eval E X) (bijective_dual_eval E X).2) D.generates⟩


end Readout

end GI.LogSquared.Coordinates.Native
end
