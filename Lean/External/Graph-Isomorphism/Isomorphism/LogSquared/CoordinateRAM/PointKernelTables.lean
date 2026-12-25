module

public import Isomorphism.LogSquared.CoordinateRAM.PointKernelOrder

@[expose] public section

/-! # Read the action of every kernel generator in the prescribed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

theorem CoverTests.lone (h : CoverTests Γ x) (v : ∀ i, (x i).Cell) (hv : Located Γ x v) :
    Scan.Table Γ (fun i => (x i).fullAction ((x i).lone (v i))) := by
  apply h.toLengths.table (g := fun i => (x i).lone (v i))
  intro β Δ e inc c d hc hd
  exact (h.pull inc).singleTest _ _ _ (hv.pull inc) hc hd

theorem CoverTests.kernel (h : CoverTests Γ x) :
    PermList Γ (fun i => (x i).D.kernel.map (x i).fullAction) := by
  let n := fun i => (x i).kernelCells.length
  let v := fun z : Σ i, Fin (n i) => (x z.1).kernelCells.get z.2
  have t := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have a := t.lone v (locateFromWord (Γ := Γ.bindFin n) (x := fun z => x z.1)
    (v := v) h.filtered.entries)
  have m := Atom.Probe.mapTables (l := fun i => (x i).kernelCells)
    (fun i => ⇑(x i).fullAction ∘ (x i).lone) h.filtered.count a
  apply Word.congr m
  intro i
  simp only [← kernel_order,List.map_map]

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
