module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreData

@[expose] public section

/-! # Write expanded rows and images from individual prime-field coefficients -/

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

variable {m : α → ℕ}

def Coefficients (Γ : Formula.Context α) (s : ∀ i, Fin (m i) → V i) :=
  ArrayRead Γ m n e p fun i j k => (c i).coord k.2
    (c i j.2 * (b i).coord k.1 (s i j.1))

theorem rowWord (hm : Num Γ m) (hn : Num Γ n) (he : Num Γ e)
    (s : ∀ i, Fin (m i) → V i) (h : Coefficients c b Γ s) :
    Word Γ (fun i => Elimination.rows (expandedBasis (c i) (b i)).tests
      (expandRows (Coordinates.readBasis (c i)).gens ((List.finRange (m i)).map (s i)))) := by
  apply (writeArray hm hn he (fun i j k => (c i).coord k.2
    (c i j.2 * (b i).coord k.1 (s i j.1))) h).congr
  intro i
  exact (expandedRows (c i) (b i) (s i)).symm

theorem mappedRows {P Q : Type} [Field P] [AddCommGroup Q] [Module P Q]
    (A : Q →ₗ[P] Q) (xs : List P) (s : List Q) :
    (expandRows xs s).map A = expandRows xs (s.map A) := by
  simp only [expandRows,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,map_smul]

theorem imageWord (hn : Num Γ n) (he : Num Γ e) (A : ∀ i, V i →ₗ[K i] V i)
    (h : Coefficients c b Γ (fun i j => A i (b i j))) :
    Word Γ (fun i => Elimination.rows (expandedBasis (c i) (b i)).tests
      ((expandedBasis (c i) (b i)).gens.map (A i))) := by
  apply (rowWord c b hn hn he (fun i j => A i (b i j)) h).congr
  intro i
  change _ = Elimination.rows _
    ((expandRows _ (Coordinates.readBasis (b i)).gens).map (A i))
  rw [mappedRows,Coordinates.readBasis_eq (b i),Coordinates.fromBasis,List.map_map]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
