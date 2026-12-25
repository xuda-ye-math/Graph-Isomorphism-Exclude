module

public import GIE.Integration.Main
public import Equivalence.Classification

/-!
# Applying the certified classification theorem

The conditional proof in GIE.Integration.Main has no import of this
application. AxiomMath's certified theorem is expressed using Tau Ceti's
catalogue. The GI library proves the implication to the concrete families
in GI.CFSG and supplies that exact argument here.
-/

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

end GIE
