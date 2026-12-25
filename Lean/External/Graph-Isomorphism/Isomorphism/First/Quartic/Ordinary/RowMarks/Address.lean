module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Numbering

@[expose] public section

/-!
# Reading and locating numbered symbols

A unique Boolean match suffices to recover an index in unary. This
way the action on a given symbol can be located by comparing its
intrinsic data with each numbered candidate in turn.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

theorem locate {n : α → ℕ} (hn : Num Γ n) (v : ∀ i, Fin (n i))
    (h : Num (Γ.bindFin n) (fun z => bit (z.2 = v z.1))) :
    Num Γ (fun i => (v i).val) := by
  apply (Num.sumFin hn (f := fun i u => if bit (u = v i) = 1 then u.val else 0)
    (h.iteEq (Num.const _ 1) (Num.finIndex Γ n) (Num.const _ 0))).congr
  intro i
  rw [Finset.sum_eq_single_of_mem (v i) (Finset.mem_univ _),ite_eq_left (bit_true rfl)]
  exact fun u _ hu => ite_eq_right (mt (bit_eq _).mp hu)

theorem read_position {f : ∀ i, (F i).Active b → ℕ}
    (hw : Word Γ (fun i => column ((F i).positionList b) (f i)))
    (k : ∀ i, Fin ((F i).positionCount b)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => f i (((F i).positionNumber b).symm (k i))) :=
  (hw.field hk).congr (fun i => position_read (F i) b (f i) (k i))

theorem read_mark {f : ∀ i, (F i).Mark b → ℕ}
    (hw : Word Γ (fun i => column ((F i).markList b) (f i)))
    (k : ∀ i, Fin ((F i).markCount b)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => f i (((F i).markNumber b).symm (k i))) :=
  (hw.field hk).congr (fun i => mark_read (F i) b (f i) (k i))

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem position_order : F.positionList b = List.ofFn (F.positionNumber b).symm := by
  change F.positionList b = List.ofFn (F.positionList b).dedup.get
  rw [List.ofFn_get,List.dedup_eq_self.mpr (positions_nodup F b)]

theorem mark_order : F.markList b = List.ofFn (F.markNumber b).symm := by
  change F.markList b = List.ofFn (F.markList b).dedup.get
  rw [List.ofFn_get,List.dedup_eq_self.mpr (marks_nodup F b)]

end

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
