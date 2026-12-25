module

public import GIE.Integration.Sharp
public import GIE.Integration.Hypergraph
public import GIE.Model.Literal
public import GIE.Structure.Seed

@[expose] public section

/-! # Graph isomorphism with an excluded clique subdivision -/

noncomputable section
namespace GIE

open GI

open GIE.Structure

theorem boundary_estimate : BoundaryEstimate width :=
  fun h l => boundary (by omega) (tall h) (by unfold width; omega)

theorem seed_estimate : SeedEstimate width := fun _ h => seed_width h

/-- The enumeration algorithm already has fixed-parameter running time. -/
theorem first_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a c : ℕ), FirstBound p a c :=
  first_exclusion classification (C := 128) (fun _ _ => ⟨by omega,le_rfl⟩)
    boundary_estimate seed_estimate

/-- One deterministic bit program works for every promised order. Neither n
nor h is an input to the program. Both groups are recovered also on rejection. -/
theorem exclusion_of_cfsg (classification : GI.CFSG) :
    ∃ (p : GI.RAM.Program) (a c : ℕ),
      ∀ (n h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s))
        (input : GI.Bits),
        3 ≤ h → r ≤ n → s ≤ n →
        GIE.ExcludesCliqueSubdivision G h →
        GIE.ExcludesCliqueSubdivision H h →
        GIE.PairEncoding G H input →
        GIE.FullAnswers p G H input (GI.LogSquaredBudget a c n h) :=
  exclusion_of_estimates classification (C := 128+1)
    (fun _ _ => ⟨by omega,linear_padding (C := 128) le_rfl⟩)
    boundary_estimate seed_estimate

end GIE
