module

public import Isomorphism.LogSquared.LightRAM.FieldFirst

@[expose] public section

/-! # Reorder the probes without changing the sequence of input rows -/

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


theorem reorder (hk : Num Γ k) (hn : Num Γ n) (v : ∀ i, V i)
    (hv : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (major (b i) (c i))).tests (v i)) := by
  apply assemble c hk hn
  intro β Δ e inc r hr
  exact TowerReduction.extract (fun i => c (e i)) (hk.weaken inc)
    (fun i => v (e i)) (hv.weaken inc) r hr

theorem reorderList (hk : Num Γ k) (hn : Num Γ n) (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (l i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (major (b i) (c i))).tests (l i)) := by
  let m := fun i => (l i).length
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hc := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul hk)
  have hr := all_rows (cs := ds) (xs := l) hc hl
  have w := reorder (Γ := Γ.bindFin m) (b := fun z => b z.1) (fun z => c z.1)
    (hk.liftFin m) (hn.liftFin m) (fun z => (l z.1).get z.2) hr
  have t := map_rows (l := l) (cs := fun i => (Coordinates.fromBasis (major (b i) (c i))).tests)
    (fun _ => id) (Elimination.count (cs := ds) (xs := l) hl) w
  simpa only [List.map_id] using t

end FieldFirst

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
