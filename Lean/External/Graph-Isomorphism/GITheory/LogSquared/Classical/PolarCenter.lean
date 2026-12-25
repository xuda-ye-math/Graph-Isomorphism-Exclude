module

public import GITheory.LogSquared.Classical.OrthogonalLift

@[expose] public section

/-!
# Every nonzero parameter survives a central quotient
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

namespace Frame
variable (A : Frame Q R) [Finite F] [Finite W]
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
noncomputable section

theorem center_test (t : F) (he : A.Z hq hd t = 1) : t = 0 := by
  have ht := slide_partner A.x hq hd ⟨t • A.y.u,A.x.rest.smul_mem t A.xy⟩
  change (A.Z hq hd t).val A.x.v = A.x.v + t • A.y.u + (-Q (t • A.y.u)) • A.x.u at ht
  rw [he,QuadraticMap.map_smul,A.y.left,smul_zero,neg_zero,zero_smul,add_zero] at ht
  have hz : t • A.y.u = 0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
  refine (smul_eq_zero.mp hz).resolve_right ?_
  intro hy
  have he' := A.y.dual
  rw [hy,polar_zero_left] at he'
  exact zero_ne_one he'

theorem noncentral (hr : R.polarBilin.Nondegenerate) {v : V} (hv : v ≠ 0) :
    A.Y hq hd v ∉ Subgroup.center (omegaGroup Q) := by
  intro hy
  apply hv
  apply hr.2 v
  intro w
  have hm := (A.heads hq hd).cross w v
  change ⁅A.X hq hd w,A.Y hq hd v⁆ = A.Z hq hd (polar R w v) at hm
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hy _)] at hm
  exact A.center_test hq hd _ hm.symm

theorem quotient_ne (hr : R.polarBilin.Nondegenerate)
    (π : omegaGroup Q →* G) (hk : π.ker ≤ Subgroup.center (omegaGroup Q))
    {v : V} (hv : v ≠ 0) : π (A.Y hq hd v) ≠ 1 :=
  fun he => A.noncentral hq hd hr hv (hk (MonoidHom.mem_ker.mpr he))

end
end Frame

end GI.LogSquared.Classical.Polar
