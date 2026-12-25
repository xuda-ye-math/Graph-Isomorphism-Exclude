module

public import GITheory.LogSquared.Classical.PolarCell
public import GITheory.LogSquared.Classical.Spanning
public import GITheory.LogSquared.Classical.PolarPairs

@[expose] public section

/-!
# A two-parameter list of additive probes
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Module (ZMod p) W]
    [IsScalarTower (ZMod p) F W] (P : Plane Q) (l : Dual (ZMod p) F)

noncomputable def probe (r : F × F) : Dual (ZMod p) W :=
  l.comp ((r.1 • Q.polarBilin P.u + r.2 • Q.polarBilin P.v).restrictScalars (ZMod p))

theorem probe_apply (r : F × F) (w : W) :
    probe P l r w = l (r.1 * polar Q P.u w + r.2 * polar Q P.v w) := rfl

noncomputable def axis [DecidableEq F] (r : F × F) : W :=
  if r.1 = 0 then r.2⁻¹ • P.u else r.1⁻¹ • P.v

theorem probe_axis [DecidableEq F] (hl : l 1 = 1) {r : F × F} (hr : r ≠ 0) :
    probe P l r (axis P r) = 1 := by
  rw [probe_apply,axis]
  split
  · rename_i he
    have hn : r.2 ≠ 0 := fun h => hr (Prod.ext he h)
    rw [he,zero_mul,zero_add,polar_smul_right,polar_comm Q P.v P.u,P.dual,
      smul_eq_mul,mul_one,mul_inv_cancel₀ hn,hl]
  rename_i he
  rw [polar_smul_right,P.dual,smul_eq_mul,mul_one,mul_inv_cancel₀ he,
    polar_smul_right,polar_self,P.right,smul_zero,smul_zero,mul_zero,add_zero,hl]

theorem probe_fixed (r : F × F) (h : omegaGroup P.tail) (w : W) :
    probe P l r ((extend P h).val w) = probe P l r w := by
  have hu := polar_eq (extend P h) P.u w
  have hv := polar_eq (extend P h) P.v w
  rw [extend_u] at hu
  rw [extend_v] at hv
  rw [probe_apply,hu,hv,probe_apply]

theorem multiple [Finite F] (hl : l 1 = 1) (f : Dual (ZMod p) F) :
    ∃ a : F, ∀ x, f x = l (a*x) := by
  let φ (a : F) : Dual (ZMod p) F := l.comp ((a • LinearMap.id : Module.End F F).restrictScalars (ZMod p))
  have inj : Function.Injective φ := by
    intro a b he
    by_contra hn
    have h : l (a * (a-b)⁻¹) = l (b * (a-b)⁻¹) := LinearMap.congr_fun he _
    have hs := sub_eq_zero.mpr h
    rw [← map_sub,← sub_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hn),hl] at hs
    exact one_ne_zero hs
  let _ : Finite (Dual (ZMod p) F) := Finite.of_injective (fun g : Dual (ZMod p) F => (g : F → ZMod p))
    (fun _ _ h => LinearMap.ext (congrFun h))
  have size : Nat.card F = Nat.card (Dual (ZMod p) F) := by
    rw [natCard_eq_pow_finrank (K := ZMod p) (V := Dual (ZMod p) F),
      Subspace.dual_finrank_eq,← natCard_eq_pow_finrank]
  obtain ⟨a,rfl⟩ := ((Nat.bijective_iff_injective_and_card φ).mpr ⟨inj,size⟩).2 f
  exact ⟨a,fun _ => rfl⟩

end GI.LogSquared.Classical.Polar
