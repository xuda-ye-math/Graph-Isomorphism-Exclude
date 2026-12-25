module

public import Isomorphism.LogSquared.LightRAM.Reorder
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAccess

@[expose] public section

/-! # Expand the input in row order and scalar-major basis order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay
namespace FieldFirst

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination


open GI.FiniteAlgebra.Transport PointBoard.Correction

theorem scaled {m : α → ℕ} (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (s : ∀ i, Fin (m i) → V i) (hs : NativeEntries b c Γ s)
    (j : ∀ i, Fin (k i * m i)) (hj : Num Γ (fun i => (j i).val)) (hm : Num Γ m) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (major (b i) (c i))).tests
      (b i (j i).divNat • s i (j i).modNat)) := by
  obtain ⟨a,d⟩ := TowerReduction.splitIndex hm j hj
  have col := Nonunit.basis_row b (fun i => (j i).divNat) h.prime h.size a
  apply assemble c h.size hn
  intro β Δ e inc r hr
  have w := hs inc (fun i => (j (e i)).modNat) r (d.weaken inc) hr
  apply ((h.weaken inc).mul _ _ (col.weaken inc) w).congr
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem series {m : α → ℕ} (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (s : ∀ i, Fin (m i) → V i) (hs : NativeEntries b c Γ s) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (major (b i) (c i))).tests
      (expandRows (Coordinates.fromBasis (b i)).gens ((List.finRange (m i)).map (s i)))) := by
  have w := PointBoard.Correction.rowWord b c hm hn h.size s (digits b c h s hs)
  apply reorderList c h.size hn
  apply w.congr
  intro i
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,tower_tests]

end FieldFirst

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
