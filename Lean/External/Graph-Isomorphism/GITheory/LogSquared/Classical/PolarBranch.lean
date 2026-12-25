module

public import GITheory.LogSquared.Classical.PolarIndex
public import GITheory.LogSquared.Classical.PolarCell
public import GITheory.LogSquared.Classical.PolarKernel

@[expose] public section

/-!
# A smaller projective action in the moving case
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut
variable {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R)
open GI.FiniteAlgebra Natural Module Twist.Data
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]

def Invariant (ρ : ProjectiveRight K G M) (j : E →* G) (S : Submodule K M) : Prop :=
  ∀ k, ∀ x ∈ S, ρ.act (j k) x ∈ S

noncomputable def restrict (ρ : ProjectiveRight K G M) (j : E →* G)
    (S : Submodule K M) (h : Invariant ρ j S) : ProjectiveRight K E S where
  act := restrictTo (fun k => ρ.act (j k)) S h
  act_mul g k := by
    obtain ⟨c,hc⟩ := ρ.act_mul (j g) (j k)
    refine ⟨c,fun x => Subtype.ext ?_⟩
    change ρ.act (j (g*k)) x.val = _
    rw [map_mul]
    exact hc _

variable (ρ : ProjectiveRight K (omegaGroup Q) M) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ finrank F W) (hr : R.polarBilin.Nondegenerate)
    (hv : 7 ≤ finrank F V)

include hr hv in
theorem moving {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (hp : (p : K) ≠ 0) (D : Plane R)
    (ha : ∃ v, A.Y hq hd v ∉ scalars ρ (MonoidHom.id _)) :
    ∃ S : Submodule K M, S ≠ ⊥ ∧ Nat.card F ^ (finrank F V - 2) * finrank K S ≤ finrank K M ∧
      Invariant ρ (A.H.comp (extend D)) S := by
  let B := A.heads hq hd
  obtain ⟨τ,ht,he⟩ := B.exact_lift ρ (MonoidHom.id _) hr hv
  obtain ⟨v,hv'⟩ := ha
  have hx : ∃ x, act τ v x ≠ x := by
    by_contra! h
    have hz := ht v
    rw [show τ (ofAdd v) = 1 from LinearEquiv.ext h] at hz
    exact hv' hz
  obtain ⟨x,hx⟩ := hx
  let _ := Module.compHom V (algebraMap (ZMod p) F)
  let _ : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have eqv (h : omegaGroup R) : ∀ u,
      MulAut.conj (ρ.act (A.H h)⁻¹) (τ (ofAdd u)) = τ (ofAdd (h.val u)) :=
    he h _ ⟨1,fun _ => by simp [B,Frame.heads]⟩
  obtain ⟨f,hn,hb,hf⟩ := normalized_drop D hr hv τ hp hx (fun h => ⟨_,eqv h⟩)
  refine ⟨_,hn,hb,fun k => ?_⟩
  have e := eqv (extend D k⁻¹)
  rw [map_inv,map_inv,inv_inv] at e
  exact preserves_cell f τ _ _ e (hf k⁻¹)

end GI.LogSquared.Classical.Polar
