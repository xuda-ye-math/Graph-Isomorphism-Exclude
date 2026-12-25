module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSylowOnto

@[expose] public section

/-!
# A normal primary kernel acts projectively trivially at every irreducible endpoint
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
variable {G H F C V : Type} [Group G] [Group H] [Field F] [Ring C] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) (f : G →* H)
open GI.LogSquared.Classical.Natural
variable {p : ℕ} [Fact p.Prime] [Finite G] [Finite F] [FiniteDimensional F V] [CharP F p]

theorem primary_projective (ρ₀ : ProjectiveRight F G V) (hp : IsPGroup p f.ker)
    (hi : InnerIrreducible ρ₀ (MonoidHom.id G)) :
    ∀ g ∈ f.ker, ∃ c : Fˣ, ∀ x, ρ₀.act g x = (c : F) • x := by
  let q := MonoidHom.id G
  let _ := Finite.of_injective _ (Module.finBasis F V).equivFun.injective
  let _ : Finite (V ≃ₗ[F] V) := Finite.of_injective (fun g : V ≃ₗ[F] V => g.toFun)
    (fun _ _ he => LinearEquiv.ext (congrFun he))
  let τ := forget ρ₀ q
  let ρ := second ρ₀ q
  obtain ⟨P,hn,hp',he⟩ := lift_normal_primary τ (onto ρ₀ q) (GI.LogSquared.Classical.Natural.central ρ₀ q) f.ker hp
  have fixed : ∀ g ∈ P, ∀ x, ρ g x = x := by
    apply primary_all ρ P hp'
    intro U hu
    refine hi U ?_
    intro g x hx
    have m := hu (representative ρ₀ q g⁻¹) x hx
    change ρ₀.act (g⁻¹)⁻¹ x ∈ U at m
    rw [inv_inv] at m
    exact m
  intro g hg
  obtain ⟨a,ha,he'⟩ := (show g⁻¹ ∈ P.map τ from he.ge (f.ker.inv_mem hg))
  obtain ⟨c,hc⟩ := (show Align ρ₀ q (τ a) (ρ a) from a.property)
  refine ⟨c, fun x => ?_⟩
  have h := hc x
  rw [he',map_inv,inv_inv,fixed a ha] at h
  exact h

theorem primary_scalar (hp : IsPGroup p f.ker)
    (hi : InnerIrreducible A.action (MonoidHom.id G)) : scalarFibre A f :=
  primary_projective f A.action hp hi

open scoped GI.LogSquared.Positions.Mixed.Stack in
theorem primary_stack {R : Type} [AddCommGroup R] [Module F R]
    (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x) (hp : IsPGroup p f.ker)
    (hi : InnerIrreducible ρ (MonoidHom.id G)) :
    scalarFibre (Stack.context R ρ one) f := by
  intro g hg
  obtain ⟨c,hc⟩ := primary_projective f ρ hp hi g hg
  exact ⟨c,fun a => LinearMap.ext fun v => hc (a v)⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

