module

public import GIReduce.LogSquared.Positions.FieldRestrict
public import GIReduce.Position.Batches.Generated

@[expose] public section

/-!
# One auxiliary input over the smaller field on the same permutation domain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace SpanField
variable {F S V C : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (D : Context F S V C)

variable (K : Type) [Field K] [Algebra K F] [Algebra K C]
    [Module K (End F V)] [IsScalarTower K F (End F V)]
    [IsScalarTower K Cᵐᵒᵖ (End F V)]

variable [IsScalarTower K F C] {e : ℕ} (b : Basis (Fin e) K F)
    {X : Type} (q : GI.Auxiliary.Input F S X V C)

def convert : GI.Auxiliary.Input K S X (End F V) C where
  letters := q.letters
  action := q.action
  faithful := q.faithful
  gens := q.gens
  top := q.top
  D := overBase q.D K
  m := e*q.m
  n := e*(q.n*q.n)
  a := (b.smulTower q.a).reindex finProdFinEquiv
  b := (b.smulTower (q.b.end.reindex finProdFinEquiv)).reindex finProdFinEquiv
  source := expandRows (Coordinates.fromBasis b).gens (ProjectiveRight.endRows q.b q.source)
  target := expandRows (Coordinates.fromBasis b).gens (ProjectiveRight.endRows q.b q.target)

theorem convert_exact : (convert K b q).solutions = q.solutions := by
  ext g
  change (overBase q.D K).aligns
    (rowSpan K (expandRows (Coordinates.fromBasis b).gens (ProjectiveRight.endRows q.b q.source)))
    (rowSpan K (expandRows (Coordinates.fromBasis b).gens (ProjectiveRight.endRows q.b q.target))) g ↔ _
  rw [expandRows_span,expandRows_span,ProjectiveRight.endRows_correct,
    ProjectiveRight.endRows_correct,overBase_iff]
  rfl

theorem sizes :
    (convert K b q).n = e*(q.n*q.n) ∧ (convert K b q).m = e*q.m ∧
    (convert K b q).source.length = q.source.length*q.n*e ∧
    (convert K b q).target.length = q.target.length*q.n*e ∧
    (convert K b q).gens = q.gens ∧ (convert K b q).action = q.action := by
  have hlen (s : List V) :
      (expandRows (Coordinates.fromBasis b).gens (ProjectiveRight.endRows q.b s)).length =
        s.length*q.n*e := by
    rw [expandRows_length,ProjectiveRight.endRows_length]
    simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]
  exact ⟨rfl,rfl,hlen _,hlen _,rfl,rfl⟩

end SpanField

end Mixed
end GI.LogSquared.Positions
end

