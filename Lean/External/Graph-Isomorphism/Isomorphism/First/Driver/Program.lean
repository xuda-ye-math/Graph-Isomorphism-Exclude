module

public import GIMachine.Driver.Run
public import Isomorphism.First.Link

@[expose] public section

/-!
# Compact intersection programs from local entry and resume routines

One register layout and two finite code blocks serve all internal
degrees and all permutation sizes. The stack code reads the same
intersection packet and writes the same reply used by the table port.
-/

namespace GI.Graph.FirstPlans

open GI.RAM GI.Faithful

abbrev Drivers :=
  ∀ d, 5 ≤ d → Faithful.Driver (Faithful.layout d) (fun x => x.Reply)

def wire (d : ℕ) : RAM.Driver.Wire (fun x : Faithful.Input d => x.Reply) where
  request x := x.payload.encode
  response x a := x.encodeReply a

structure Stack (inner : Interface) (D : Drivers) where
  registers : RAM.Driver.Registers
  slot : registers.slot = inner.slot
  body : RAM.Driver.Code
  mode : ∀ d s, inner.prepared d s → s.reg registers.mode = []
  A : ℕ
  k : ℕ
  intervals : ∀ d (hd : 5 ≤ d), RAM.Driver.Local registers body (inner.prepared d) (wire d)
    (fun x => x.Good) (D d hd) A k

namespace Stack

variable {inner : Interface} {D : Drivers} (K : Stack inner D)

def program : Program := RAM.Driver.program K.registers K.body

theorem execute {a b : ℕ}
    (correct : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d), x.Good ((D d hd).solve x).answer)
    (branches : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      ((D d hd).solve x).tree.Branches (Scales.mk d).P a b)
    (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) (s : State) (hs : inner.prepared d s)
    (hi : s.reg inner.slot = x.payload.encode) :
    let y := (D d hd).solve x
    RunsTo K.program s (s.set inner.slot (x.encodeReply y.answer))
      ((K.A+11) * (x.degree + 2 + d + y.tree.cost)^(K.k+1+8*(a+b))) := by
  have h := (K.intervals d hd).run (correct d hd) (a := a) (b := b) x
    (branches d hd x) s hs (K.mode d s hs) (by rw [K.slot]; exact hi)
  rw [K.slot] at h
  exact h

end Stack

end GI.Graph.FirstPlans
