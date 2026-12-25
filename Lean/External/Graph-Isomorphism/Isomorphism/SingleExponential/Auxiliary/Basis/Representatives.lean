module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Quotient
public import GIReduce.Auxiliary.Residue.Coordinates
public import GIMachine.Quartic.Elimination.Intersect

@[expose] public section

/-!
# Reading the indexed basis of quotient coordinates

Retain normal representatives of the ordered quotient generators.
Echelon reduction on the quotient tests then gives the precise
ordered basis used by the comparison algorithms.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue

namespace Quotient

section

variable {p n : ℕ} [Fact p.Prime] {M : Type} [Ring M] [Algebra (ZMod p) M]
    (b : Basis (Fin n) (ZMod p) M)
    {J : Ideal M} [J.IsTwoSided] (l : List M)
    (h : rowSpan (ZMod p) l = J.restrictScalars (ZMod p))

abbrev coord := (axes b).quotient l h
abbrev basis := (Computed.basis b l h).2
abbrev sectionMap := (axes b).representatives l h

theorem representatives (s : List (M ⧸ J)) :
    Elimination.rows (coord b l h).tests s = matrix b (s.map (sectionMap b l h)) := by
  rw [Elimination.rows,matrix,Elimination.rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,Elimination.values,coord,Coordinates.quotient,List.map_map]
  rfl

theorem generators :
    Elimination.rows (coord b l h).tests (coord b l h).gens =
      Elimination.rows (Elimination.residualTests (axes b) l) (axes b).gens := by
  rw [representatives,Elimination.residual_table]
  change matrix b (((axes b).gens.map _).map _) = _
  rw [List.map_map]
  rfl

theorem indexed :
    columns (basis b l h) b (sectionMap b l h) =
      Elimination.rows (coord b l h).tests
        (echelon (coord b l h).gens (coord b l h).tests) := by
  let c := coord b l h
  let xs := echelon c.gens c.tests
  have hs := echelon_correct c.gens c.tests (fun z _ => c.separates z)
  have eq : ⇑(basis b l h) = xs.get := by
    funext j
    exact rowsBasis_apply xs (hs.1.trans c.spans) hs.2 j
  rw [columns,show (axes (basis b l h)).gens = xs from by
    change (List.finRange xs.length).map (basis b l h) = xs
    rw [eq]
    exact List.map_get_finRange xs,representatives]

end

end Quotient

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
