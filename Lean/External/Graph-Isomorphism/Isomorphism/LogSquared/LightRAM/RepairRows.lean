module

public import Isomorphism.LogSquared.LightRAM.RepairAccess
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAccess

@[expose] public section

/-! # Assemble both lists in exactly the order of the linear solver -/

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

set_option maxHeartbeats 900000
namespace Data
variable (h : Data aux Γ t)
include h

theorem table {v : ∀ i, Fin (t i).x.N.m → (t i).x.N.V} (hv : Values Γ t v) :
    NativeEntries (fun i => (t i).x.B.e) (fun i => unitsBasis (t i).b) Γ
      (fun i => tensorRows (t i).b (v i)) := by
  intro β Δ e inc j k hj hk
  apply (h.rectangular hv inc j k hj hk).congr
  intro i
  exact congrArg (Elimination.row (Coordinates.fromBasis (t (e i)).x.B.e).tests)
    (PointBoard.Correction.rank_entry (t (e i)).b (v (e i) (j i).divNat) (j i).modNat (k i)).symm

variable (r : ∀ i, (t i).S)

abbrev job (i : α) := (t i).call (h.visible.ordered i) (r i)

theorem rowsWord {v : ∀ i, Fin (t i).x.N.m → (t i).x.N.V} (hv : Values Γ t v)
    (l : ∀ i, List (End (t i).x.B.F (t i).x.N.V))
    (hl : ∀ i, l i = (List.finRange ((t i).x.N.m * (t i).x.N.n)).map
      (tensorRows (t i).b (v i))) :
    Word Γ (fun i => (h.job r i).rows
      (expandRows (V := End (t i).x.B.F (t i).x.N.V) (Coordinates.readBasis (t i).x.B.e).gens (l i))) := by
  let : ∀ i, Module (ZMod (t i).x.B.p) (End (t i).x.B.F (t i).x.N.V) :=
    fun i => Module.compHom _ (algebraMap (ZMod (t i).x.B.p) (t i).x.B.F)
  let : ∀ i, IsScalarTower (ZMod (t i).x.B.p) (t i).x.B.F (End (t i).x.B.F (t i).x.N.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let B := fun i => unitsBasis (t i).b
  let S := fun i => tensorRows (t i).b (v i)
  let c := fun i => (t i).x.B.e
  have d : PointBoard.Correction.Coefficients c B Γ S := digits c B h.visible.field S (h.table hv)
  have n := h.visible.data.n
  apply (rowWord c B (h.visible.data.m.mul n) (n.mul n) h.visible.field.size S d).congr
  intro i
  rw [hl]
  rfl

theorem sourceWord :
    Word Γ (fun i => (h.job r i).rows (h.job r i).request.rs) :=
  h.rowsWord r (v := fun i => (t i).left) h.left (fun i => ((t i).question (r i)).source) (fun i => (t i).source (r i))

theorem targetWord (hr : Scan.Table Γ (fun i => (t i).u (r i))) :
    Word Γ (fun i => (h.job r i).rows (h.job r i).request.ts) :=
  h.rowsWord r (v := fun i => (t i).right (r i)) (h.right r hr) (fun i => ((t i).question (r i)).target) (fun i => (t i).target (r i))

end Data
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
