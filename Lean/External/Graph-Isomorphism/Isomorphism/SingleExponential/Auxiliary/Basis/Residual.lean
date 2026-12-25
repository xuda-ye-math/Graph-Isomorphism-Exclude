module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Representatives
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Radical

@[expose] public section

/-!
# Quotient maps from displayed ideal rows

Compute the representatives of the quotient basis in ambient
coordinates. Pulling back the reduced generators yields the
quotient map in precisely that basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue

namespace Quotient

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    {J : ∀ i, Ideal (M i)} [∀ i, (J i).IsTwoSided]
    (h : Shown Γ b) (l : ∀ i, List (M i))
    (hl : ∀ i, rowSpan (ZMod (p i)) (l i) = (J i).restrictScalars (ZMod (p i)))
    (r : Word Γ (fun i => matrix (b i) (l i)))
include h r

theorem generated :
    Word Γ (fun i => Elimination.rows (coord (b i) (l i) (hl i)).tests
      (coord (b i) (l i) (hl i)).gens) :=
  (Elimination.residual (fun i => axes (b i)) (fun i => (axes (b i)).gens) l
    h.prime h.width h.basis r).congr fun i => (generators (b i) (l i) (hl i)).symm

theorem embedding : Map Γ (fun i => basis (b i) (l i) (hl i)) b
    (fun i => sectionMap (b i) (l i) (hl i)) := by
  let c := fun i => coord (b i) (l i) (hl i)
  have m : Num Γ (fun i => (c i).tests.length) :=
    h.width.congr fun i => ((axes (b i)).quotient_lengths (l i) (hl i)).2.symm
  have e := Elimination.echelon (fun i => (c i).tests) (fun i => (c i).gens)
    h.prime m (generated h l hl r)
  exact ⟨⟨h.prime,Elimination.count e⟩,h,e.congr fun i => (indexed (b i) (l i) (hl i)).symm⟩

theorem projection : Map Γ b (fun i => basis (b i) (l i) (hl i))
    (fun i => (Ideal.Quotient.mkₐ (ZMod (p i)) (J i)).toLinearMap) := by
  have a := embedding h l hl r
  refine ⟨h,a.source,?_⟩
  apply a.pullRows (fun i => (axes (b i)).representatives_injective (l i) (hl i))
    (fun i => (coord (b i) (l i) (hl i)).gens)
  exact (generated h l hl r).congr fun i => representatives (b i) (l i) (hl i) _

end Quotient

namespace Residue

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    (h : Nonunit.Visible Γ b)
include h

theorem radical : Word Γ (fun i => matrix (b i)
    (Computed.radicalRows (b i) (Double.Base.prime (p i)))) :=
  UnitRAM.radical_basis h

theorem map : Map Γ b
    (fun i => (Computed.semisimple (b i) (Double.Base.prime (p i))).2)
    (fun i => (Ideal.Quotient.mkₐ (ZMod (p i)) (Ring.jacobson (M i))).toLinearMap) :=
  Quotient.projection (show Shown Γ b from ⟨h.prime,h.size⟩) _
    (fun i => (Computed.radical (b i) (Double.Base.prime (p i))).2) (radical h)

theorem algebra : Nonunit.Visible Γ
    (fun i => (Computed.semisimple (b i) (Double.Base.prime (p i))).2) :=
  Map.quotient (fun i => Ideal.Quotient.mkₐ (ZMod (p i)) (Ring.jacobson (M i)))
    (fun i => Ideal.Quotient.mkₐ_surjective (ZMod (p i)) (Ring.jacobson (M i))) (map h) h

end Residue

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
