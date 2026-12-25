module

public import Isomorphism.LogSquared.LightRAM.RepairRows
public import Isomorphism.LogSquared.LightRAM.Orbit
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreColumns
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRunBatch

@[expose] public section

/-! # The conjugation matrices for every generator in the selected kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows MulOpposite

variable {α : Type} {Γ : Formula.Context α} {t : α → Patch} {aux : Solver}
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

namespace Data
variable (h : Data aux Γ t)
include h

attribute [local instance] Job.baseModule Job.baseTower

set_option maxHeartbeats 1000000 in
theorem image (r : ∀ i, (t i).S) (k : ∀ i, (t i).T)
    (hk : Scan.Table Γ (fun i => (h.job r i).act (k i))) :
    Word Γ (fun i => (h.job r i).rows ((h.job r i).images (k i))) := by
  have conv : Convert Γ (fun i => (h.job r i).act) (fun i => (t i).w) :=
    h.extend.comp (fun i => (t i).T.subtype)
  let g := fun i => (t i).element (k i)
  let A := fun i => (t i).x.N.D.action.act (g i)
  let B := fun i => unitsBasis (t i).b
  let c := fun i => (t i).x.B.e
  have f := h.visible.field
  have n := h.visible.data.n
  have w := h.visible.forward g (conv.table k hk)
  have read := readActions (fun i => (t i).b) f n A w
  have data : NativeEntries c B Γ (fun i j => (A i).conj (B i j)) :=
    conjugateRows c (fun i => (t i).b) f n A read.1 read.2
  let : ∀ i, Module (ZMod (t i).x.B.p) (End (t i).x.B.F (t i).x.N.V) :=
    fun i => Module.compHom _ (algebraMap (ZMod (t i).x.B.p) (t i).x.B.F)
  let : ∀ i, IsScalarTower (ZMod (t i).x.B.p) (t i).x.B.F (End (t i).x.B.F (t i).x.N.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact PointBoard.Correction.imageWord c B (n.mul n) f.size (fun i => (A i).conj.toLinearMap)
    (digits c B f (fun i j => (A i).conj (B i j)) data)

theorem matrices (r : ∀ i, (t i).S) : Word Γ (fun i => (h.job r i).matrices) := by
  refine runBatch (h.job r) h.width (h.selected_tables r) ?_
  intro β Δ e inc k hk
  exact (h.pull (Δ := Δ) e inc.port inc.value).image (fun i => r (e i)) k hk

end Data
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
