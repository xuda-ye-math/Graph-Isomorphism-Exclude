module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Rank

@[expose] public section

/-! # Read a finite two-column directory in the order of its first occurrences -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

structure Directory where
  A : Type
  [dec : DecidableEq A]
  l : List A
  nd : l.Nodup
  all : ∀ a, a ∈ l
  row : A → ℕ
  pos : A → ℕ
  unique : ∀ x y, row x = row y → pos x = pos y → x = y

attribute [instance] Directory.dec
namespace Directory
variable (D : Directory)

abbrev length := D.l.dedup.length
abbrev rank := GI.Faithful.Rows.rank D.l D.all

theorem read_eq (k : Fin D.length) (f : D.A → ℕ) :
    field (column D.l f) k.val = f (D.rank.symm k) := by
  obtain ⟨x,rfl⟩ := D.rank.surjective k
  rw [Equiv.symm_apply_apply]
  exact RowMarks.read f D.nd D.all x

theorem test (k : Fin D.length) (x : D.A) :
    (D.row (D.rank.symm k) = D.row x ∧ D.pos (D.rank.symm k) = D.pos x) ↔ k = D.rank x := by
  rw [← D.rank.symm_apply_eq]
  exact ⟨fun h => D.unique _ _ h.1 h.2,fun h => ⟨congrArg D.row h,congrArg D.pos h⟩⟩

structure Display (Γ : Formula.Context α) (D : α → Directory) : Prop where
  size : Num Γ (fun i => (D i).length)
  rows : Word Γ (fun i => column (D i).l (D i).row)
  positions : Word Γ (fun i => column (D i).l (D i).pos)

namespace Display
variable {D : α → Directory} (h : Display Γ D)
include h

theorem liftFin (n : α → ℕ) : Display (Γ.bindFin n) (fun z => D z.1) :=
  ⟨h.size.liftFin n,h.rows.liftFin n,h.positions.liftFin n⟩

theorem unpack (k : ∀ i, Fin (D i).length) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (D i).row ((D i).rank.symm (k i))) ∧
    Num Γ (fun i => (D i).pos ((D i).rank.symm (k i))) :=
  ⟨(h.rows.field hk).congr (fun i => (D i).read_eq _ _),
    (h.positions.field hk).congr (fun i => (D i).read_eq _ _)⟩

theorem number (x : ∀ i, (D i).A) (hr : Num Γ (fun i => (D i).row (x i)))
    (hp : Num Γ (fun i => (D i).pos (x i))) : Num Γ (fun i => ((D i).rank (x i)).val) := by
  let n := fun i => (D i).length
  obtain ⟨s,t⟩ := (h.liftFin n).unpack Sigma.snd (Num.finIndex Γ n)
  apply RowMarks.locate h.size (fun i => (D i).rank (x i))
  exact (bit_and (bit_eq_num s (hr.liftFin n)) (bit_eq_num t (hp.liftFin n))).congr
    (fun z => congrArg bit (propext ((D z.1).test z.2 (x z.1))))

end Display
end Directory

end GI.LogSquared.Wide.Wire.ShortBoards
end
