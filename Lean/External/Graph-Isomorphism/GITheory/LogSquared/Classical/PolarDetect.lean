module

public import GITheory.LogSquared.Classical.PolarProbe

@[expose] public section

/-!
# Completeness of the two-parameter search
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

variable [Finite F] [Finite W] (hl : l 1 = 1)
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (τ : Multiplicative W →* (M ≃ₗ[K] M))

include hl

omit [Finite W] in
theorem probe_form (f : Dual (ZMod p) W) (hz : ∀ w : P.rest, f w.val = 0) :
    ∃ r, f = probe P l r := by
  have part (v : W) : ∃ a : F, ∀ t : F, f (t • v) = l (a*t) :=
    multiple l hl (f.comp ((LinearMap.toSpanSingleton F W v).restrictScalars (ZMod p)))
  obtain ⟨a,ha⟩ := part P.v
  obtain ⟨b,hb⟩ := part P.u
  refine ⟨(a,b),LinearMap.ext fun w => ?_⟩
  obtain ⟨x,rfl⟩ := P.surjective w
  rw [probe_apply,P.first,P.second]
  change f (x.1.1 • P.u + x.1.2 • P.v + x.2.val) = l (a*x.1.2 + b*x.1.1)
  rw [map_add,map_add,hz,add_zero,ha,hb,map_add,add_comm]

include hq hd

theorem probe_detects [FiniteDimensional K M] (hp : (p : K) ≠ 0) {v : W} {x : M}
    (hx : act τ v x ≠ x) (he : ∀ h : omegaGroup Q, ∃ a : M ≃ₗ[K] M,
      ∀ u, MulAut.conj a (τ (ofAdd u)) = τ (ofAdd (h.val u))) :
    ∃ r : F × F, r ≠ 0 ∧ cell τ (probe P l r) ≠ ⊥ := by
  obtain ⟨f,hf,hn,_⟩ := polar_drop hq hd τ hp hx he
  obtain ⟨h,hh⟩ := clear_tail P hq hd f (fun hz => zero_ne_one (α := ZMod p)
    (by rw [hz] at hf; exact hf))
  obtain ⟨r,hr⟩ := probe_form P l hl (f.comp (h.val.restrictScalars (ZMod p)).toLinearMap) hh
  obtain ⟨a,ha⟩ := he h
  obtain ⟨T⟩ := arrow f τ h a ha
  refine ⟨r,?_,?_⟩
  · intro hz
    have e := LinearMap.congr_fun hr (h.val.symm v)
    change f (h.val (h.val.symm v)) = _ at e
    rw [LinearEquiv.apply_symm_apply,hf,hz,probe_apply] at e
    simp at e
  rw [← hr]
  have hpos : 0 < finrank K (cell τ f) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
  rw [T.restrict.finrank_eq] at hpos
  exact Submodule.nontrivial_iff_ne_bot.mp (finrank_pos_iff.mp hpos)

end GI.LogSquared.Classical.Polar
