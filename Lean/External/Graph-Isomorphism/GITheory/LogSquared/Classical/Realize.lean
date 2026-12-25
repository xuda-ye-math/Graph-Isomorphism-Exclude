module

public import GITheory.LogSquared.Classical.Summand
public import GITheory.LogSquared.Classical.Factors
public import GITheory.LogSquared.Classical.Minimal

@[expose] public section

/-!
# Genuine realizations for an action on the parameter group

The only group-theoretic input beyond preservation of the multiplier
is the splitting property for projective representations.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural
universe u

def Sections (K : Type u) (G : Type*) [Field K] [Group G] : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (Q : ProjectiveRight K G V), Splits Q (MonoidHom.id G)

variable {K : Type u} [Field K] {G : Type*} [Group G]
    {U Z : Type} [AddCommGroup U] [AddCommGroup Z] (D : Data U Z K)
    (π : G → (U ≃+ U))

structure Preserves : Prop where
  mul : ∀ g h z, π (g*h) z = π g (π h z)
  phase : ∀ g z w, D.phase (π g z) (π g w) = D.phase z w

variable [Fintype U] [IsAlgClosed K]

theorem realize (hc : (Fintype.card U : K) ≠ 0) (h : D.Preserves π) (split : Sections K G) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : Nontrivial V) (A : U → (V ≃ₗ[K] V)) (ρ : G →* (V ≃ₗ[K] V)),
      D.Acts A ∧ Simple A ∧ Fintype.card U = (finrank K V)^2 ∧
      ∀ g, Implements A (π g) (ρ g) := by
  obtain ⟨V,A,hn,ha,hs,_,hd⟩ := D.implementing hc
  let _ : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨ρ,hr⟩ := D.genuine A π ha hs hc h.mul h.phase (split V)
  exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,A,ρ,ha,hs,hd,hr⟩

theorem realize_full [MulAction G U] {ℓ : ℕ} (he : ∀ x : U, ℓ • x = 0)
    (hc : (Fintype.card U : K) ≠ 0) (ha : ∀ g u, π g u = g • u)
    (hp : ∀ g z w, D.phase (π g z) (π g w) = D.phase z w) (split : Sections K G) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : Nontrivial V) (ρ : G →* (V ≃ₗ[K] V)) (F : Factors U Z ℓ ρ),
      F.form = D ∧ F.shift = π ∧ Simple F.op := by
  have h : D.Preserves π := ⟨fun g k z => by rw [ha,ha,ha,mul_smul],hp⟩
  obtain ⟨V,_,_,_,_,A,ρ,hA,hs,hd,hr⟩ := D.realize π hc h split
  exact ⟨V,_,_,inferInstance,inferInstance,ρ,⟨D,A,π,ha,he,hA,hd,hr⟩,rfl,rfl,hs⟩

end GI.LogSquared.Classical.Twist.Data
