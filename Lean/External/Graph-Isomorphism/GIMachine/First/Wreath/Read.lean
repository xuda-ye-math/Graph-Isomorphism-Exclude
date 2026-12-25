module

public import GIMachine.First.Wreath.View

@[expose] public section

/-!
# Formulas for the aligned-block accessors
-/

namespace GI.RAM.First.Blocks

open Formula

variable {α : Type} {Γ : Context α} {v : α → View} {w : α → Bits} {i j : α → ℕ}

structure Readable (Γ : Context α) (v : α → View) : Prop where
  degree : Num Γ (fun x => (v x).degree)
  arity : Num Γ (fun x => (v x).arity)
  shift : Word Γ (fun x => (v x).shift)
  matching : Word Γ (fun x => (v x).matching)
  ambient : Word Γ (fun x => (v x).ambient)
  stabilizers : Word Γ (fun x => (v x).stabilizers)
  cells : Word Γ (fun x => (v x).cells)

theorem readable (hw : Word Γ w) : Readable Γ (fun x => inspect (w x)) := by
  let one := Num.const Γ 1
  let s := hw.headField
  let q := hw.field one
  let shift := hw.afterFields (Num.const _ 2)
  let matching := shift.afterFields (s.add one)
  let ambient := matching.afterFields (q.add one)
  let stabilizers := ambient.afterFields (((s.add one).mul ambient.headField).add one)
  let cells := stabilizers.afterFields ((((s.add q).add (Num.const _ 2)).mul
    stabilizers.headField).add one)
  exact ⟨s,q,shift,matching,ambient,stabilizers,cells⟩

namespace Readable

variable (h : Readable Γ v)
include h

theorem lift : Readable Γ.bind (fun z => v z.1) :=
  ⟨h.degree.lift,h.arity.lift,h.shift.lift,h.matching.lift,
    h.ambient.lift,h.stabilizers.lift,h.cells.lift⟩

theorem move (hi : Num Γ i) : Num Γ (fun x => (v x).move (i x)) :=
  (h.shift.field (hi.add (Num.const _ 1))).sub (Num.const _ 1)

theorem partner (hi : Num Γ i) : Num Γ (fun x => (v x).partner (i x)) :=
  (h.matching.field (hi.add (Num.const _ 1))).sub (Num.const _ 1)

theorem size : Num Γ (fun x => (v x).size) := h.ambient.headField

theorem count : Num Γ (fun x => (v x).count) := h.stabilizers.headField

theorem generator (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => (v x).generator (i x) (j x)) :=
  (Meet.image_num (h.degree.add (Num.const _ 1)) h.ambient hi hj).sub (Num.const _ 1)

theorem first (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => (v x).first (i x) (j x)) :=
  (Meet.image_num ((h.degree.add h.arity).add (Num.const _ 2)) h.stabilizers hi hj).sub
    (Num.const _ 1)

theorem second (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => (v x).second (i x) (j x)) :=
  (Meet.image_num ((h.degree.add h.arity).add (Num.const _ 2)) h.stabilizers hi
    ((h.degree.add (Num.const _ 1)).add hj)).sub (Num.const _ 1)

theorem cell (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun x => (v x).cell (i x) (j x)) :=
  Restrict.cell_word h.degree h.arity h.cells hi hj

end Readable

end GI.RAM.First.Blocks
