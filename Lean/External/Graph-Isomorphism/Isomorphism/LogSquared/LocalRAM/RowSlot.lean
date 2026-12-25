module

public import Isomorphism.LogSquared.LocalRAM.FullPanel
public import Isomorphism.First.Quartic.Ordinary.RowLinks.Relations

@[expose] public section

/-!
# Finding the original slot of a late relation

The slot test only uses positions. No mark alphabet or scale
register is needed to read the original cutoff.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

structure Observation {α : Type} (Γ : Formula.Context α) {b : Bool} (x : α → Instance b) : Prop where
  data : Data Γ x
  top : Layers.TopData Γ (fun i => (x i).F)
  pointwise : ∀ i, FrameTable.Pointwise (x i).F

namespace Observation

theorem liftFin {α : Type} {Γ : Context α} {b : Bool} {x : α → Instance b}
    (h : Observation Γ x) (n : α → ℕ) :
    Observation (Γ.bindFin n) (fun i => x i.1) := by
  have g := h.data
  exact ⟨⟨g.parameter.liftFin n,g.degree.liftFin n,g.measure.liftFin n,
    g.packet.liftFin n,Word.liftFin g.slice n,Word.liftFin g.source n,
    Word.liftFin g.left n,Word.liftFin g.right n,Word.liftFin g.offset n⟩,
    h.top.liftFin n,fun i => h.pointwise i.1⟩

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
    (h : Observation Γ x) (o : First.Quartic.Inflation.Affine.Height.Operations)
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
theorem cutoff {x : α → Instance true} (h : Observation Γ x)
    (a : ∀ i, (x i).source.Row true) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (x i).source.lateLevel (a i)) :=
  (Weight.level h.data.given h.pointwise o (fun i => (x i).source.slot true (a i))
    (h.row_slot o a ha)).sub (Num.const _ 1)


end Observation

end Bilateral
end GI.LogSquared.Wide.Wire
end
