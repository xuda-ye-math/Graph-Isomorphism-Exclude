module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreExpand

@[expose] public section

/-! # Write the identity rows of the scalar-restricted basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.Quartic GI.FiniteAlgebra.Transport Module
open GI.FiniteAlgebra (Coordinates)
variable {p e n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    (c : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))

theorem expandedWidth (hn : Num Γ n) (he : Num Γ e) :
    Num Γ (fun i => (expandedBasis (c i) (b i)).tests.length) := by
  apply (hn.mul he).congr
  intro i
  rw [probes,List.length_map,axes,List.length_product,List.length_finRange,List.length_finRange]

theorem expandedUnit (hp : Num Γ p) (hn : Num Γ n) (he : Num Γ e) :
    Word Γ (fun i => Elimination.rows (expandedBasis (c i) (b i)).tests
      (expandedBasis (c i) (b i)).gens) := by
  let f := fun i (j k : Fin (n i) × Fin (e i)) =>
    (c i).coord k.2 (c i j.2 * (b i).coord k.1 (b i j.1))
  have read : ArrayRead Γ n n e p f := by
    intro β Δ a inc j k j₁ j₂ k₁ k₂
    have z := Coeff.zero Δ (fun i => p (a i))
    apply (Coeff.iteEq k₁ j₁ (Coeff.iteEq k₂ j₂ (Coeff.one (hp.weaken inc)) z) z).congr
    intro i
    by_cases h : (k i).1.val = (j i).1.val
    · simp [f,Basis.coord_apply,Finsupp.single_apply,← Fin.val_inj,h,eq_comm]
    simp [f,Basis.coord_apply,Finsupp.single_apply,← Fin.val_inj,h,Ne.symm h]
  apply (writeArray hn hn he f read).congr
  intro i
  refine (expandedRows (c i) (b i) (b i)).symm.trans ?_
  rw [expandedBasis,expanded,Coordinates.readBasis_eq (b i)]
  rfl


end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
