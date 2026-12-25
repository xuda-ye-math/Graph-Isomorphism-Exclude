module

public import GIE.Integration.Strict
public import GIE.Affine.Plan

@[expose] public section

/-! # Strict descent and the graph bound under the two explicit structural estimates -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open Labels Descent

theorem descent_of_cfsg (classification : GI.CFSG) : Nonempty Provider :=
  strict_of_abelian classification (Gap.abelian_plan classification)

theorem list_of_cfsg (classification : GI.CFSG) :
    ∃ (r : RAM.Program) (a c : ℕ), ListBound r a c :=
  (descent_of_cfsg classification).elim (list_of_provider classification)

theorem boundary_of_cfsg (classification : GI.CFSG) :
    ∃ a, BoundarySolver (listScale a) :=
  (descent_of_cfsg classification).elim (boundary_of_provider classification)

theorem adaptive_sharp (classification : GI.CFSG) :
    ∃ (r : RAM.Program) (a c : ℕ), Adaptive r a c (fun b => (Nat.clog 2 (b+2))^2) :=
  (descent_of_cfsg classification).elim (adaptive_of_provider classification)

theorem exclusion_of_estimates (classification : GI.CFSG)
    {b : ℕ → ℕ} {C : ℕ} (poly : ∀ h, 3 ≤ h → 2 ≤ b h ∧ b h+2 ≤ (h+2)^C)
    (boundary : BoundaryEstimate b) (seed : SeedEstimate b) : UniformExclusion :=
  sharp_exclusion (adaptive_sharp classification) poly boundary seed

end GIE
