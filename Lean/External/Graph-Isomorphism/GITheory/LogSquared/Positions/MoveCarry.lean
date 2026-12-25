module

public import GITheory.LogSquared.Positions.MoveChosen

@[expose] public section

/-!
# Scalar extension preserves a certificate for a small nontrivial part
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

variable {ι : Type} (b : Basis ι E V) (L : IntermediateField K E)
    (U : Submodule L (form b L))

variable (h : Defined ρ b L) (H : Subgroup G)
include h

theorem preserves (hp : Preserves (localAction ρ b L h) H U) : Preserves ρ H (up b L U) := by
  intro g hg
  change up b L U ≤ (up b L U).comap (ρ.act g)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact inside b L _ _ (hp g hg x hx)

theorem silent (W : Submodule L (form b L)) (hs : Silent (localAction ρ b L h) H U W) :
    Silent ρ H (up b L U) (up b L W) := by
  intro g hg
  change up b L W ≤ (up b L U).comap (ρ.act g - LinearMap.id)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact inside b L _ _ (hs g hg x hx)

theorem extension [Fintype ι] [FiniteDimensional E V] {n : ℕ}
    (A : Flag (localAction ρ b L h) H n) :
    ∃ D : Flag ρ H n, D.mass ρ H ≤ A.mass (localAction ρ b L h) H := by
  refine A.carry _ _ ρ H (up b L) ?_ ?_ ?_ (fun W => up_dim b L W) (fun W => preserves ρ b L W h H)
    (fun W => silent ρ b L W h H)
  · apply Submodule.finrank_eq_zero.mp
    rw [up_dim,finrank_bot]
  · exact full b L fun x => inside b L _ x Submodule.mem_top
  exact fun _ _ he => Submodule.span_mono (Set.image_mono he)

end Descent
end Movement

end GI.LogSquared.Positions
end

