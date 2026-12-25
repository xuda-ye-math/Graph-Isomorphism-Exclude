module

public import Isomorphism.LogSquared.LightRAM.Scaled
public import Isomorphism.LogSquared.LightRAM.RepairLists

@[expose] public section

/-! # Recover both span tables with one matrix unit for each input column -/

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


open PointBoard.Correction GI.FiniteAlgebra.Transport

variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
include h hn

theorem getValues (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (l i))) :
    NativeEntries b c Γ (fun i => (l i).get) := by
  intro β Δ e inc j r hj hr
  have d := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  have w := row_at (Γ := Δ) (cs := fun i => (Coordinates.fromBasis (tower (b (e i)) (c (e i)))).tests)
    (xs := fun i => l (e i)) (d.weaken inc) (hl.weaken inc) (i := j) hj
  exact TowerReduction.extract (fun i => c (e i)) (h.size.weaken inc)
    (fun i => (l (e i)).get (j i)) w r hr

omit [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)] in
theorem rankValues {m : α → ℕ} (v : ∀ i, Fin (m i) → V i) (hv : NativeEntries b c Γ v) :
    NativeEntries b (fun i => unitsBasis (c i)) Γ (fun i => Repair.tensorRows (c i) (v i)) := by
  intro β Δ e inc j r hj hr
  obtain ⟨jr,jc⟩ := TowerReduction.splitIndex (hn.weaken inc) j hj
  obtain ⟨rr,rc⟩ := TowerReduction.splitIndex (hn.weaken inc) r hr
  have w := hv inc (fun i => (j i).divNat) (fun i => (r i).divNat) jr rr
  apply (Word.iteEq jc rc w (h.weaken inc).zero).congr
  intro i
  dsimp only [Repair.tensorRows]
  rw [PointBoard.Correction.rank_entry]
  change (if (j i).modNat.val = (r i).modNat.val then _ else _) = _
  rw [show (finProdFinEquiv.symm (j i)).2.val = (j i).modNat.val from rfl]
  split <;> rfl

variable [∀ i, Module (ZMod (p i)) (End (K i) (V i))]

theorem converted (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (l i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (major (b i) (unitsBasis (c i)))).tests
      (expandRows (Coordinates.fromBasis (b i)).gens (ProjectiveRight.endRows (c i) (l i)))) := by
  let m := fun i => (l i).length
  have hm : Num Γ m := Elimination.count (cs := fun i =>
    (Coordinates.fromBasis (tower (b i) (c i))).tests) (xs := l) hl
  have w : NativeEntries b (fun i => unitsBasis (c i)) Γ
      (fun i => Repair.tensorRows (c i) (l i).get) :=
    rankValues c h hn (fun i => (l i).get) (getValues c h hn l hl)
  apply (series (fun i => unitsBasis (c i)) h (hn.mul hn) (hm.mul hn)
    (fun i => Repair.tensorRows (c i) (l i).get) w).congr
  intro i
  rw [← Repair.orderedRows,List.map_get_finRange]

end FieldFirst

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
