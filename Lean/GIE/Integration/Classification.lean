module

public import GIE.Integration.Main
public import GIE.Integration.Anchors
public import GIE.Integration.Preliminary
public import GIE.Integration.Seeds
public import GIE.Parameters.Saving
public import GIE.Crown.Obstruction
public import Equivalence.Classification

/-! # Applying the certified classification theorem
Only this module of GIE applies the GI bridge from AxiomMath's certified
classification to GI.CFSG. All conditional proofs are available separately. -/

namespace GIE

/-- The excluded-topological-minor theorem, with no classification parameter. -/
public theorem exclusion : UniformExclusion :=
  exclusion_of_cfsg GI.Equivalence.classification

/-- The very same program satisfies the expanded evaluator specification. -/
public theorem exclusion_checked :
    ∃ (p : GI.RAM.Program) (a c : ℕ), FullBound p a c ∧ Literal p a c := by
  obtain ⟨p,a,c,h⟩ := exclusion
  exact ⟨p,a,c,h,literal_iff.mp h⟩

/-- The repeated-edge hypergraph consequence uses the same classification proof. -/
public theorem hypergraph :
    ∃ (p : GI.RAM.Program) (a c : ℕ), Hypergraph.Bound p a c :=
  hypergraph_of_cfsg GI.Equivalence.classification

/-- The binary incidence interface includes the price of decoding every row. -/
public theorem incidence :
    ∃ (p : GI.RAM.Program) (a c : ℕ), Hypergraph.MatrixBound p a c :=
  incidence_of_cfsg GI.Equivalence.classification

/-- Seed-compatible cosets on the two closures, with the masks and
the action on their canonically numbered slots. -/
public theorem restriction :
    ∃ (p : GI.RAM.Program) (a c : ℕ), RestrictionBound p a c :=
  restriction_of_cfsg GI.Equivalence.classification

/-- The program accepts the tuple length limit but receives no tuple. -/
public theorem anchors :
    ∃ (p : GI.RAM.Program) (a c : ℕ), AnchorBound p a c :=
  anchors_of_cfsg GI.Equivalence.classification

/-- Test a supplied triple. An unsuccessful structural test has its own reply. -/
public theorem parameters :
    ∃ (p : GI.RAM.Program) (a c : ℕ), ParameterBound p a c :=
  parameters_of_cfsg GI.Equivalence.classification

/-- No triple, bound or decomposition is supplied to this graph program. -/
public theorem race :
    ∃ (p : GI.RAM.Program) (a c : ℕ), RaceBound p a c :=
  race_of_cfsg GI.Equivalence.classification

/-- Replacing the list solver adds at most the smaller of the width
and the squared logarithm of the largest batch encountered. -/
public theorem preliminary : PreliminaryTransfer :=
  preliminary_of_cfsg GI.Equivalence.classification

/-- The compact encoding supplies no map on the complements of the seeds. -/
public theorem compact :
    ∃ (p : GI.RAM.Program) (a b : ℕ), CompactBound p a b :=
  compact_of_cfsg GI.Equivalence.classification

end GIE
