module

public import GIMachine.Graph.Rooted.Packet.Encode
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# Constructing rooted requests and reading replies on the bit machine

The two inner loops have their own degrees. An outer loop emits the
two columns consecutively for each generator. All coordinates in the
loop bodies start at zero. Only permutation labels are incremented.
-/

namespace GI.Graph.Rooted.Packet

open GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Context α} {a : α → Packet}

theorem word (hp : Num Γ (fun y => (a y).p)) (hx : Num Γ (fun y => (a y).x))
    (hc : Num Γ (fun y => (a y).count))
    (hf : Num Γ.bind.bind (fun z => (a z.1.1).first z.1.2 z.2))
    (hs : Num Γ.bind.bind (fun z => (a z.1.1).second z.1.2 z.2))
    (hv : Num Γ.bind (fun z => (a z.1).color z.2)) :
    Word Γ (fun y => (a y).encode) := by
  have first := Word.tabulate' hp.lift (hf.add (Num.const _ 1)).put
  have second := Word.tabulate' hx.lift (hs.add (Num.const _ 1)).put
  have pair := ((hp.lift.put.append first).append hx.lift.put).append second
  have header := (hp.put.append hx.put).append hc.put
  exact ((header.append (Word.tabulate' hc pair)).append hx.put).append (Word.tabulate' hx hv.put)

variable {p x i j : α → ℕ} {w : α → Bits}

theorem readFirst_num (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun y => readFirst (p y) (x y) (w y) (i y) (j y)) := by
  have offset := (((hp.add hx).add (Num.const _ 2)).mul hi).add hj
  exact (hw.field (offset.add (Num.const _ 2))).sub (Num.const _ 1)

theorem readSecond_num (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun y => readSecond (p y) (x y) (w y) (i y) (j y)) := by
  have offset := ((((hp.add hx).add (Num.const _ 2)).mul hi).add hp).add hj
  exact (hw.field (offset.add (Num.const _ 3))).sub (Num.const _ 1)

end GI.Graph.Rooted.Packet
