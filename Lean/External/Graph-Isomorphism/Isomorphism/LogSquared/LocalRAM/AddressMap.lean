module

public import Isomorphism.LogSquared.LocalRAM.OriginalIndex

@[expose] public section

/-! # Two-way access between retained and full mark numbers -/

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

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Thin

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

structure Directory (Γ : Context α) {d : α → ℕ} {j : ∀ i, Internal (d i)}
    (F : ∀ i, Frame (j i)) (b : Bool) : Prop where
  length : Num Γ (fun i => Marks.count (F i) b)
  entries : Word Γ (fun i => addresses (F i) b)

namespace Directory

theorem build (n : Num Γ (fun i => (F i).markCount b))
    (mask : Num (Γ.bindFin (fun i => (F i).markCount b)) (fun z => bit (kept (F z.1) b z.2))) :
    Directory Γ F b := by
  constructor
  · exact (Num.sumFin n (f := fun i k => bit (kept (F i) b k)) mask).congr
      (fun i => (count (F i) b).symm)
  exact (RowMarks.tabulate n
    (fun i k => if kept (F i) b k then Codec.nat.put k.val else [])
    (filtered mask (Num.finIndex Γ _))).congr (fun i => (addresses_eq (F i) b).symm)

variable (h : Directory Γ F b)
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Directory Δ (fun i => F (e i)) b := ⟨h.length.weaken inc,h.entries.weaken inc⟩

theorem full (k : ∀ i, Fin (Marks.count (F i) b)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (original (F i) b (k i)).val) :=
  (h.entries.field hk).congr fun i => read_original (F i) b (k i)

theorem back (k : ∀ i, Fin (Marks.count (F i) b))
    (hk : Num Γ (fun i => (original (F i) b (k i)).val)) :
    Num Γ (fun i => (k i).val) := by
  let n := fun i => Marks.count (F i) b
  have all : Directory (Γ.bindFin n) (fun z => F z.1) b :=
    ⟨h.length.liftFin n,h.entries.liftFin n⟩
  apply locate h.length k
  apply (bit_eq_num (all.full Sigma.snd (Num.finIndex Γ n)) (hk.liftFin n)).congr
  intro i
  exact congrArg bit (propext (Fin.val_inj.trans (injective _ _).eq_iff))

end Directory

end Thin

end Bilateral
end GI.LogSquared.Wide.Wire
end
