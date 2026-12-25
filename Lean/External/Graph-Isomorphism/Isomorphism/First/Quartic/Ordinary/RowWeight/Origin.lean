module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Slot
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Measured

@[expose] public section

/-!
# Reading the original slot of a row

A row is an orbit of the aligned kernel. Every position in the orbit
has the same original slot. A search over positions therefore recovers
the slot without making any assumption on how a child of the row was
chosen in the abstract orbit layer.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

private theorem slot_iff {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (b : Bool) (a : x.Row b) (t : Fin F.m) :
    (∃ k, ((x.layer b).layer.parent k).val = a.val ∧
      (((F.positionNumber b).symm k).val.1.val = t.val)) ↔ t = x.slot b a := by
  simp only [Fin.val_inj]
  constructor
  · rintro ⟨k,hk,ht⟩
    apply ht.symm.trans
    apply x.slot_eq
    rw [Frame.RowSource.rowOf,Equiv.apply_symm_apply,hk]
  rintro rfl
  exact ⟨(x.layer b).child a,(x.layer b).child_parent a,rfl⟩

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x) (o : First.Quartic.Inflation.Affine.Height.Operations)
    (a : ∀ i, (x i).source.Row b) (ha : Num Γ (fun i => (a i).val))
include h o ha

theorem slot_test (t : ∀ i, Fin (x i).F.m) (ht : Num Γ (fun i => (t i).val)) :
    Num Γ (fun i => bit (t i = (x i).source.slot b (a i))) := by
  let n := fun i => (x i).F.positionCount b
  have u := h.data.system h.top h.pointwise o
  have g := h.liftFin n
  have axis := RowMarks.axes g.data.given g.pointwise o b
  have hi := Num.finIndex Γ n
  have hp := (u.liftFin n).parent Sigma.snd hi
  have hv := axis.slot Sigma.snd hi
  have test := bit_and (bit_eq_num hp (ha.liftFin n)) (bit_eq_num hv (ht.liftFin n))
  exact (GI.RAM.First.Atom.General.Orbits.witness u.positions (fun i k =>
    (((x i).source.layer b).layer.parent k).val = (a i).val ∧
      ((((x i).F.positionNumber b).symm k).val.1.val = (t i).val)) test).congr
    fun i => congrArg bit (propext (slot_iff (x i).source b (a i) (t i)))

theorem row_slot : Num Γ (fun i => ((x i).source.slot b (a i)).val) := by
  let n := fun i => (x i).F.m
  have hn : Num Γ n := Layers.Visible.slots h.data.given.parts.1
  exact RowMarks.locate hn _ ((h.liftFin n).slot_test o (fun z => a z.1)
    (ha.liftFin n) Sigma.snd (Num.finIndex _ _))

omit h ha in
theorem cutoff {x : α → Instance true} (h : Measured Γ x)
    (a : ∀ i, (x i).source.Row true) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (x i).source.lateLevel (a i)) :=
  (Weight.level h.data.given h.pointwise o (fun i => (x i).source.slot true (a i))
    (h.row_slot o a ha)).sub (Num.const _ 1)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

