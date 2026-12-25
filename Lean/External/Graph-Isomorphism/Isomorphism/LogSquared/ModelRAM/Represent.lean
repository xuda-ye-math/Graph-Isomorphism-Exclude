module

public import Isomorphism.LogSquared.ModelRAM.Coordinates
public import GIMachine.First.Atom.Probe.Tables
public import Isomorphism.First.Quartic.Projection.Enumerate

@[expose] public section

/-! # Converting between matrix rows and regular permutation tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {x y : ∀ i, (d i).G}

theorem CoordinateTable.permutation (w : CoordinateTable Γ u m d r)
    (h : Grid Γ u m (fun i => (r i).matrix (x i))) :
    Scan.Table Γ (fun i => (d i).act (x i)) := by
  let n := fun i => (d i).n
  apply Scan.table w.rows.count
  apply (w.lift n).index (x := fun z => x z.1 * (d z.1).rows.get z.2)
  apply Word.congr ((h.lift n).mul w.entries (w.space.lift n))
  intro z
  simp only [map_mul]

theorem CoordinateTable.recover (w : CoordinateTable Γ u m d r)
    (h : Scan.Table Γ (fun i => (d i).act (x i))) :
    Grid Γ u m (fun i => (r i).matrix (x i)) := by
  have e : Grid Γ u m (fun i => (r i).matrix 1) := by
    apply Word.congr w.space.identity
    intro i
    simp only [map_one]
  have id := w.index (x := fun _ => 1) e
  have n := h.apply (j := fun i => (d i).rank 1) id
  apply (w.rows.get (fun i => (d i).act (x i) ((d i).rank 1)) n).congr
  intro i
  change (u i).matrix ((r i).matrix ((d i).rank.symm
    ((d i).rank (x i * (d i).rank.symm ((d i).rank 1))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,mul_one]

set_option maxHeartbeats 700000 in
theorem CoordinateTable.permutations (w : CoordinateTable Γ u m d r) :
    PermList Γ (fun i => (d i).rows.map (d i).act) := by
  refine Atom.Probe.mapTables (l := fun i => (d i).rows) (n := fun i => (d i).n)
    (fun i => (d i).act) w.rows.count ?_
  let k := fun i => (d i).n
  have h := CoordinateTable.permutation (Γ := Γ.bindFin k)
    (u := fun z => u z.1) (m := fun z => m z.1) (d := fun z => d z.1)
    (r := fun z => r z.1) (x := fun z => (d z.1).rows.get z.2) (w.lift k) w.entries
  exact h

end GI.LogSquared.Wide.Wire.ModelPlay
end
