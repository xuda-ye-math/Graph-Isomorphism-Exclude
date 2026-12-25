module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Finish
public import GIMachine.Quartic.Ordinary.Suspension.Control

@[expose] public section

/-!
# One finite RAM program for tagged ordinary traces

The driver takes a root word and a tape of available external replies.
It returns the next request or the completed reply. The program depends
only on the register reserve and the finite source block.
-/

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion

def program (k : ℕ) (B : Block) : Program :=
  Suspension.driver (QuarticSuspension.control k) B

def A (_k : ℕ) (B : Block) := 8192 * (Suspension.scale B)^2

def b : ℕ := 2

theorem A_pos (k : ℕ) (B : Block) : 0 < A k B := by
  unfold A Suspension.scale
  positivity

variable {k d n : ℕ} {B : Block} {x y : Bits} {pre rest : List (Bits × Bits)}

theorem Trace.run (h : Trace k d B x y (pre ++ rest) n)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put d) :
    RunsTo (program k B) ((s.set (32+k) (tape pre)).set 0 x) (s.set 0 (event y rest))
      (A k B * (2+x.length+(tape pre).length+n)^b) :=
  Suspension.finish (QuarticSuspension.control k) ⟨hs,hd⟩ h

theorem Trace.complete (h : Trace k d B x y pre n)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put d) :
    RunsTo (program k B) ((s.set (32+k) (tape pre)).set 0 x) (s.set 0 (false :: y))
      (A k B * (2+x.length+(tape pre).length+n)^b) :=
  Trace.run (rest := []) (by rw [List.append_nil]; exact h) s hs hd

theorem Trace.interrupted {request reply : Bits}
    (h : Trace k d B x y (pre ++ (request,reply) :: rest) n)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put d) :
    RunsTo (program k B) ((s.set (32+k) (tape pre)).set 0 x) (s.set 0 (true :: request))
      (A k B * (2+x.length+(tape pre).length+n)^b) :=
  Trace.run h s hs hd

end GI.Quartic.OrdinaryRAM
