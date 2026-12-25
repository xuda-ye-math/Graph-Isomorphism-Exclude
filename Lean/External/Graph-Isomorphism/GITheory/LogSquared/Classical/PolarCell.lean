module

public import GITheory.LogSquared.Classical.PolarNormalize

@[expose] public section

/-!
# The fourth hyperbolic plane stabilizes a small rational cell
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Module (ZMod p) W]
    [IsScalarTower (ZMod p) F W] [Finite F] [Finite W]
    (P : Plane Q) (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    (l : Dual (ZMod p) W)

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (τ : Multiplicative W →* (M ≃ₗ[K] M))

omit [Finite F] [Finite W] in
theorem preserves_cell (h : omegaGroup Q) (a : M ≃ₗ[K] M)
    (ha : ∀ v, MulAut.conj a (τ (ofAdd v)) = τ (ofAdd (h.val v)))
    (hf : ∀ v, l (h.val v) = l v) : ∀ x ∈ cell τ l, a x ∈ cell τ l := by
  let T : Arrow τ l l := {
    move := h.val.restrictScalars (ZMod p)
    transform := a
    dual := hf
    intertwine := fun v x => by
      have he := ha v
      rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
      exact congrArg (fun b : M ≃ₗ[K] M => b x) he.symm }
  exact fun _ hx => T.carries hx

include hq hd in
theorem normalized_drop [FiniteDimensional K M] (hp : (p : K) ≠ 0)
    {v : W} {x : M} (hx : act τ v x ≠ x)
    (he : ∀ h : omegaGroup Q, ∃ a : M ≃ₗ[K] M,
      ∀ u, MulAut.conj a (τ (ofAdd u)) = τ (ofAdd (h.val u))) :
    ∃ f : Dual (ZMod p) W, cell τ f ≠ ⊥ ∧
      Nat.card F ^ (finrank F W - 2) * finrank K (cell τ f) ≤ finrank K M ∧
      ∀ (k : omegaGroup P.tail) (u : W), f ((extend P k).val u) = f u := by
  obtain ⟨l,hl,hn,hb⟩ := polar_drop hq hd τ hp hx he
  obtain ⟨h,hh⟩ := normal_form P hq hd l (fun hz => zero_ne_one (α := ZMod p)
    (by rw [hz] at hl; exact hl))
  obtain ⟨a,ha⟩ := he h
  obtain ⟨T⟩ := arrow l τ h a ha
  refine ⟨l.comp (h.val.restrictScalars (ZMod p)).toLinearMap,?_,?_,hh⟩
  · have hpos : 0 < finrank K (cell τ l) :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
    rw [T.restrict.finrank_eq] at hpos
    exact Submodule.nontrivial_iff_ne_bot.mp (finrank_pos_iff.mp hpos)
  rw [← T.restrict.finrank_eq]
  exact hb

end GI.LogSquared.Classical.Polar
