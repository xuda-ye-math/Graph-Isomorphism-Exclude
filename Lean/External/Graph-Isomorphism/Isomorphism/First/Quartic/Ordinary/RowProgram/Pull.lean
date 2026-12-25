module

public import Isomorphism.First.Quartic.Ordinary.RowProgram.Finish

@[expose] public section

/-!
# Compiling a restoration step with a suspended root

A successful projection call places its answer in front of the whole
saved state. The decoder reads both framed prefixes, recomputes the
necessary panel data from the root, and replaces only the saved state.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.Quartic.Aligned.Common
open GI.Quartic.Large.Replay (record)

structure Receipt (b : Bool) where
  r : Entry b
  state : Bits
  answer : Bits
  next : Bits

namespace Receipt

variable {b : Bool} (t : Receipt b)

def input := record t.answer (record t.state t.r.x.visible)
def output := record t.next t.r.x.visible

variable {α : Type} (s : α → Receipt b)

theorem compile (o : First.Quartic.Inflation.Affine.Height.Operations) (k : ℕ)
    (h : ∀ {Γ : Formula.Context α}, Rows.Measured Γ (fun i => (s i).r.x) →
      Word Γ (fun i => (s i).state) → Word Γ (fun i => (s i).answer) →
      Word Γ (fun i => (s i).next)) :
    ∃ p : Code, ∀ i, p.Runs k (s i).r.x.d (s i).input (s i).output := by
  let d := fun i => (s i).r.x.d
  let v := fun i => (s i).input
  let Γ := Code.ports d v
  apply Code.compile d v k (fun i => (s i).r.x.hd)
  obtain ⟨hr,hu⟩ := Fields.split (w := fun i => (s i).answer)
    (tail := fun i => record (s i).state (s i).r.x.visible)
    ((Code.read d v).drop (Num.const _ 1))
  obtain ⟨hs,hx⟩ := Fields.split (w := fun i => (s i).state)
    (tail := fun i => (s i).r.x.visible) (hu.drop (Num.const _ 1))
  have hm := Rows.Measured.read (x := fun i => (s i).r.x)
    (Code.degree d v) (Code.work d v) hx
    (fun i => (s i).r.positive) (fun i => (s i).r.pointwise) o
  exact (Word.bit Γ true).append ((Fields.frame_word (h hm hs hr)).append hx)

end Receipt

end GI.Quartic.OrdinaryRAM.Regular.Comparison

