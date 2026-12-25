module

public import Isomorphism.First.Quartic.Ordinary.Residual.Trace
public import GIMachine.First.Layer.Mark
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Initializing the ordinary root

Two framed fields precede the payload. Its measured size is sixteen
plus the remaining bit length. Prepending that number and an ordinary
tag gives a root word in exactly the format also used by its descendants.
The register holding the remaining tape is untouched.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.FrameTable.Promotion
open GI.RAM.Quartic.Aligned.Common

structure Source where
  key : Bits
  vector : Bits
  payload : Bits

namespace Source

variable (x : Source)

def input := Driver.frame x.key ++ (Driver.frame x.vector ++ x.payload)

def root := false :: (Codec.nat.put (16 + x.payload.length) ++ x.input)

theorem root_length : x.root.length ≤ 18 + 2*x.input.length := by
  simp only [root, List.length_cons, List.length_append, Codec.nat_length, input]
  omega

theorem visible : 16 + x.payload.length ≤ 16 + x.input.length := by
  simp only [input,List.length_append]
  omega

theorem word : Word (Restrict.single input) root := by
  have hw := Restrict.input input
  have first := (Fields.split (w := key) (tail := fun a => Driver.frame a.vector ++ a.payload) hw).2
  have last := (Fields.split (w := vector) (tail := payload) first).2
  exact (Word.bit _ false).append (((Num.const _ 16).add last.length).put.append hw)

def prepare := Level.compile word

theorem run (k : ℕ) (s : State) (hs : Ports (6+k) s) (l : List (Bits × Bits)) :
    let t := s.set (32+k) (tape l)
    RunsTo (prepare.code (3+k)) (t.set 0 x.input) (t.set 0 x.root)
      (prepare.A * (x.input.length + 1) ^ prepare.b) := by
  intro t
  have hh : high (3+k) (t.set 0 x.input) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    unfold t
    rw [State.set_other _ (show i ≠ 32+k by omega)]
    exact hs.2 i (by omega)
  have hw := prepare.run _ x _ hh (State.set_here ..)
  rwa [State.set_set] at hw

end Source

end GI.Quartic.OrdinaryRAM
