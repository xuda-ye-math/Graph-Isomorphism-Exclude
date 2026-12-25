module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimProject

@[expose] public section

/-! # Advance the ordered pivot list and the projected rows together -/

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
theorem advance (ys : ∀ i, List (V i))
    (hy : Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests (ys i))) :
    Word Γ (fun i => pair (Coordinates.fromBasis (tower (b i) (c i))).tests
      (projectRows ((c i).coord (j i)) (xs i))
      (ys i ++ (pivot (xs i) ((c i).coord (j i))).toList)) := by
  let ds := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests
  have hd := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  let m := fun i => (xs i).length
  have hr := all_rows (cs := ds) (xs := xs) hd hx
  have hs := TowerReduction.extract (Γ := Γ.bindFin m) (b := fun z => b z.1)
    (fun z => c z.1) (h.size.liftFin m)
    (fun z => (xs z.1).get z.2) hr (fun z => j z.1) (hj.liftFin m)
  have hz := vanishes (Γ := Γ.bindFin m) (fun z => Coordinates.fromBasis (b z.1))
    (fun z => (c z.1).repr ((xs z.1).get z.2) (j z.1)) hs
  apply by_pivot (xs := xs) (fun i => (c i).coord (j i))
    (Elimination.count (cs := ds) (xs := xs) hx) hz
  · intro β e he
    apply ((First.Labels.writePair hx hy).reindex e).congr
    intro i
    have q := he i
    rw [pair,q,Option.toList_none,List.append_nil]
    unfold pivot at q
    rw [projectRows,q]
    rfl
  · intro β e r hr he
    let y := fun i => (xs (e i)).get (r i)
    let d := fun i => ds (e i)
    have hv := row_at (Γ := Γ.reindex e) (cs := d) (xs := fun i => xs (e i))
      (i := r) (hd.reindex e) (hx.reindex e) hr
    have hp := clearColumn (fun i => c (e i)) (h.reindex e) (hn.reindex e)
      (fun i => j (e i)) (hj.reindex e) (fun i => xs (e i)) (hx.reindex e) y hv he
    have hw := append_rows (cs := d) (xs := fun i => ys (e i)) (ys := fun i => [y i])
      (hy.reindex e) (singleton (cs := d) (x := y) hv)
    apply (First.Labels.writePair hp hw).congr
    intro i
    rw [pair,he i,Option.toList_some]

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
