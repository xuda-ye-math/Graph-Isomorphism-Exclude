module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimPivot

@[expose] public section

/-! # Normalize a pivot in the extension and clear its column on the prime tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
    [∀ i, DecidableEq (K i)]
open GI.RAM.Quartic.Elimination

variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i)))
include h hn hj hx

set_option maxHeartbeats 600000 in
theorem clearColumn (y : ∀ i, V i)
    (hy : Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (y i)))
    (he : ∀ i, pivot (xs i) ((c i).coord (j i)) = some (y i)) :
    Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (projectRows ((c i).coord (j i)) (xs i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  let m := fun i => (xs i).length
  let a := fun i => (c i).repr (y i) (j i)
  have ha := TowerReduction.extract c h.size y hy j hj
  have hv := TowerReduction.smul c h hn (fun i => (a i)⁻¹) y (h.inverse a ha) hy
  let v := fun i => (a i)⁻¹ • y i
  let f := fun i (x : V i) => x - (c i).repr x (j i) • v i
  have hr := all_rows (p := p) (V := V) (cs := ds) (xs := xs)
    (Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)) hx
  have hs := TowerReduction.extract (Γ := Γ.bindFin m) (b := fun z => b z.1)
    (fun z => c z.1) (h.size.liftFin m)
    (fun z => (xs z.1).get z.2) hr (fun z => j z.1) (hj.liftFin m)
  have hw := TowerReduction.smul (Γ := Γ.bindFin m) (b := fun z => b z.1)
    (fun z => c z.1) (h.liftFin m) (hn.liftFin m)
    (fun z => (c z.1).repr ((xs z.1).get z.2) (j z.1)) (fun z => v z.1) hs (hv.liftFin m)
  apply (map_rows (l := xs) (cs := ds) f (Elimination.count (cs := ds) (xs := xs) hx)
    (sub_row (Γ := Γ.bindFin m) (ds := fun z => ds z.1) (x := fun z => (xs z.1).get z.2)
      (y := fun z => (c z.1).repr ((xs z.1).get z.2) (j z.1) • v z.1)
      (h.prime.liftFin m) hr hw)).congr
  intro i
  have eq := he i
  unfold pivot at eq
  rw [projectRows,eq]
  rfl

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
