module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullSingle

@[expose] public section

/-! # Compute the kernel suffix by filtering the original ordered cells -/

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

variable (a : PointBoard)

def inKernel (c : a.Cell) := decide (a.value c = 1)
def kernelCells := a.cells.filter a.inKernel

def accepted (p : a.D.lifted.Point) :=
  decide (a.D.read (a.A.color p.val.1) p.val.2 = 1)

def singleAt (p : a.D.lifted.Point) :=
  a.D.lifted.single p.val.1 ⟨p.val.2,p.property⟩

theorem accepted_entry : a.accepted ∘ a.fullPoint = a.inKernel := by
  funext c
  change decide (a.D.read (a.shade c.1) (a.entry c) = 1) = _
  rw [read_entry]
  rfl

theorem kernel_order : a.kernelCells.map a.lone = a.D.kernel := by
  have h : (a.coverDomain.filter a.accepted).map a.singleAt = a.D.kernel := by
    unfold coverDomain Layout.points
    rw [List.filter_flatMap,List.map_flatMap]
    unfold Atlas.kernel
    apply congrArg (fun f => a.positions.flatMap f)
    funext z
    erw [List.filter_map,List.map_map]
    rfl
  rw [← h,← a.fullCells,List.filter_map,accepted_entry,List.map_map]
  rfl

theorem locateFromWord {v : ∀ i, (x i).Cell}
    (w : Word Γ (fun i => (x i).address (v i))) : Located Γ x v := by
  refine ⟨w.headField.congr fun _ => field_zero _ _,?_⟩
  apply (w.field (Num.const _ 1)).congr
  intro i
  rw [address,show 1 = 0+1 from rfl,field_succ,field_zero]

theorem CoverTests.kernelCell (h : CoverTests Γ x)
    (v : ∀ i, (x i).Cell) (hv : Located Γ x v) :
    Num Γ (fun i => bit ((x i).inKernel (v i) = true)) := by
  have t := h.localProduct (e := id) ⟨id,fun _ _ => rfl⟩ _ .unit v _
    hv (h.unit (fun i => (v i).1) hv.site) (fun _ => rfl)
  apply t.congr
  intro i
  apply congrArg bit
  apply propext
  change (x i).value (v i) * 1 = (x i).value ((x i).unitCell (v i).1) ↔ _
  rw [unit_value,mul_one,inKernel,decide_eq_true_eq]

theorem CoverTests.filtered (h : CoverTests Γ x) :
    Archive.Visible Γ (fun i => (x i).address) (fun i => (x i).kernelCells) := by
  apply h.cells.filter (fun i => (x i).inKernel)
  let n := fun i => (x i).cells.length
  have t := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  exact t.kernelCell (fun i => (x i.1).cells.get i.2)
    (locateFromWord (Γ := Γ.bindFin n) (x := fun z => x z.1)
      (v := fun z => (x z.1).cells.get z.2) h.cells.entries)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
