module

public import GIMachine.Graph.Rooted.Assignment
public import GIMachine.Graph.Rooted.Expressions.Packets
public import GIMachine.Graph.Rooted.Pair.Formula
public import GIMachine.Graph.Rooted.Responses
public import GIMachine.Graph.Rooted.Scan.Word

@[expose] public section

/-!
# Finite commands used between service invocations

The register bank contains both adjacency matrices, the current mask
and the previous reply. In each round register zero is replaced three
times, first with an endpoint packet and then once for each readout.
-/

namespace GI.Graph.Rooted

open RAM.Formula

variable {α : Type} {Γ : Context α} {p x : α → ℕ} {w : α → Bits}

theorem first_computable (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w) :
    Table.Computable Γ (fun i => firstTable (p i) (x i) (w i)) :=
  ⟨hw.field (Num.const _ 0), Packet.readFirst_num hp.lift.lift hx.lift.lift hw.lift.lift
    (Num.index Γ).lift (Num.index Γ.bind)⟩

theorem second_computable (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w) :
    Table.Computable Γ (fun i => secondTable (p i) (x i) (w i)) :=
  ⟨hw.field (Num.const _ 0), Packet.readSecond_num hp.lift.lift hx.lift.lift hw.lift.lift
    (Num.index Γ).lift (Num.index Γ.bind)⟩

end GI.Graph.Rooted

namespace GI.RAM.Rooted

open Formula GI.Graph.Rooted

def order (s : State) := (s.reg 7).length
def left (s : State) := (s.reg 9).length - 1
def right (s : State) := (s.reg 3).length - 1
def current (s : State) := Pair.picture (order s) (s.reg 34) (s.reg 35) (s.reg 31)
def buffer (s : State) := firstTable (current s).oldDomain.size (s.reg 33).length (s.reg 32)

theorem order_num : Num ports order := (read (i := 7) (by unfold visible; decide)).length

theorem left_num : Num ports left :=
  (read (i := 9) (by unfold visible; decide)).length.sub (Num.const _ 1)

theorem right_num : Num ports right :=
  (read (i := 3) (by unfold visible; decide)).length.sub (Num.const _ 1)

theorem current_computable : Picture.Computable ports current :=
  Pair.picture_computable order_num (read (i := 34) (by unfold visible; decide))
    (read (i := 35) (by unfold visible; decide)) (read (i := 31) (by unfold visible; decide))

theorem buffer_computable : Table.Computable ports buffer :=
  first_computable current_computable.oldDomain.size
    (read (i := 33) (by unfold visible; decide)).length
    (read (i := 32) (by unfold visible; decide))

def firstCall (s : State) := s.set 0 (askEqual (current s) (s.reg 33).length (s.reg 32))
def secondCall (s : State) := s.set 0 (askColor (current s) (s.reg 0))
def thirdCall (s : State) := s.set 0 (askEdge (current s) (s.reg 0))

variable {deg : ℕ} (hd : 40 ≤ deg)

include hd

theorem first_command : Implements deg firstCall :=
  write hd (i := 0) (by unfold visible; decide) (current_computable.equalPacket buffer_computable)

theorem second_command : Implements deg secondCall := by
  have sz := current_computable.arcs.size
  have t := first_computable (current_computable.oldDomain.size.add sz) (sz.mul sz)
    (read (i := 0) (by unfold visible; decide))
  exact write hd (i := 0) (by unfold visible; decide) (current_computable.colorPacket t)

theorem third_command : Implements deg thirdCall := by
  have sz := current_computable.next.oldDomain.size
  have x := current_computable.fresh.size
  have w := read (i := 0) (by unfold visible; decide)
  exact write hd (i := 0) (by unfold visible; decide)
    (current_computable.edgePacket (first_computable sz x w) (second_computable sz x w))

def finishCall (s : State) :=
  s.set 0 (Pair.finish (order s) (left s) (current s) (buffer s))

theorem finish_command : Implements deg finishCall :=
  write hd (i := 0) (by unfold visible; decide)
    (Pair.finish_word order_num left_num current_computable buffer_computable)

end GI.RAM.Rooted
