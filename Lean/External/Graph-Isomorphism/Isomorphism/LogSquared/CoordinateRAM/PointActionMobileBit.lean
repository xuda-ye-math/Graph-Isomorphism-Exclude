module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBlockSlots

@[expose] public section

/-! # Detect a moving position by a bounded scan of the visible block list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
variable (x : ∀ b, Slot (y b)) (hx : SlotKnown Γ y x)

theorem slotEqual (z : ∀ b, Slot (y b)) (hz : SlotKnown Γ y z)
    (u : SlotKnown Γ y x) : Num Γ (fun b => bit (z b = x b)) := by
  apply (bit_eq_num hz u).congr
  intro b
  exact congrArg bit (propext (Fin.val_inj.trans (slotOrder_spec (y b)).orderEquiv.symm.injective.eq_iff))

theorem mobile_iff (u : ChiefJob) (r : Index u) (v : Slot u) :
    (∃ j, slotOf u r ((addresses u r).get j) = v) ↔
    Native.movable u.D u.covers u.main (atRow u r) v := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(addresses u r).get j,hj⟩
  rintro ⟨a,ha⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((Blocks.order (frame u r)).full a)
  exact ⟨j,(congrArg (slotOf u r) hj).trans ha⟩

include h hi hx in
theorem mobileBit :
    Num Γ (fun b => bit (Native.movable (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (x b))) := by
  let l := fun b => addresses (y b) (i b)
  let n := fun b => (l b).length
  let q := fun b (j : Fin (n b)) => slotOf (y b) (i b) ((l b).get j) = x b
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have z := slotFromBlock (h.pull _ inc) (fun t => i t.1) (hi.liftFin n)
    (fun t => (l t.1).get t.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  have hn : Num Γ n := (selection h i hi).blockList.length
  have tk : SlotKnown (Γ.bindFin n) (fun t => y t.1) (fun t => x t.1) := Num.liftFin hx n
  have ht := slotEqual (Γ := Γ.bindFin n) (y := fun t => y t.1) (fun t => x t.1)
    (fun t => slotOf (y t.1) (i t.1) ((l t.1).get t.2)) z tk
  have hb := bit_exists (q := q) hn ht
  exact hb.congr fun b => congrArg bit (propext (mobile_iff (y b) (i b) (x b)))

end JobTape


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
