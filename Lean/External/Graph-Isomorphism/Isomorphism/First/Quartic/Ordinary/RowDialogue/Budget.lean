module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowProgram.Compile
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Replay

@[expose] public section

/-!
# Charging the local programs of a comparison

Bound a stored word and the reply by the same number. The record
containing the two fits in four times that number. Within the remaining
factor of two there is room for the degree and both scales. Register
growth then bounds the stored output of the pullback, even for an
answer outside the validity predicate of the abstract problem.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Replay

structure Capacity (d M : ℕ) : Prop where
  two : 2 ≤ M
  degree : d ≤ M
  scale : (Scales.mk d).W ≤ M
  work : Timing.work d ≤ M

namespace Capacity

variable {d M B : ℕ} (h : Capacity d M)
include h

theorem mono (hm : M ≤ B) : Capacity d B :=
  ⟨h.two.trans hm,h.degree.trans hm,h.scale.trans hm,h.work.trans hm⟩

theorem direct {v : Bits} (hv : v.length ≤ M) : size d v ≤ 8*M := by
  obtain ⟨_,_,_,_⟩ := h
  unfold size
  omega

theorem record_size {v w : Bits} (hv : v.length ≤ M) (hw : w.length ≤ M) :
    size d (record v w) ≤ 8*M := by
  obtain ⟨_,_,_,_⟩ := h
  rw [size,record_length]
  omega

end Capacity

namespace Code

variable {p : Code} {k d M : ℕ} {v w : Bits}

theorem Runs.mono (h : p.Runs k d v w) (hm : p.fee (size d v) ≤ M) :
    Local k d p.program v w M := fun z => (h z).mono hm

theorem Runs.length (h : p.Runs k d v w) :
    w.length ≤ v.length + p.fee (size d v) := by
  simpa only [held,State.set_here] using
    Driver.register_length (h [] (witness k d)) 0

theorem mono (p : Code) {u v : ℕ} (h : u ≤ v) : p.fee u ≤ p.fee v :=
  Nat.mul_le_mul_left p.A (Nat.pow_le_pow_left h _)

theorem poly (p : Code) : Poly p.fee :=
  ⟨p.A,p.b,fun n => p.mono (Nat.le_succ n)⟩

end Code

structure Round where
  probe : Code
  pull : Code

namespace Round

variable (s : Round)

def pass : Pass := ⟨s.probe.program,s.pull.program⟩
def allowance (M : ℕ) := 8*M + s.probe.fee (8*M) + s.pull.fee (8*M)

theorem poly : Poly s.allowance := by
  have h := (Poly.const 8).mul Poly.input
  exact (h.add (s.probe.poly.comp h)).add (s.pull.poly.comp h)

theorem room (M : ℕ) : M ≤ s.allowance M := by
  unfold allowance
  omega

theorem probe_bound {k d M : ℕ} {v w : Bits} (h : Capacity d M)
    (hv : v.length ≤ M) (hr : s.probe.Runs k d v w) :
    Local k d s.pass.probe v w (s.allowance M) := by
  apply hr.mono
  exact (s.probe.mono (h.direct hv)).trans (by unfold allowance; omega)

theorem pull_bound {k d M : ℕ} {v w u : Bits} (h : Capacity d M)
    (hv : v.length ≤ M) (hw : w.length ≤ M) (hr : s.pull.Runs k d (record v w) u) :
    Local k d s.pass.pull (record v w) u (s.allowance M) ∧ u.length ≤ s.allowance M := by
  have hl := s.pull.mono (h.record_size hv hw)
  have hu := hr.length
  have ht := h.two
  rw [record_length] at hu
  unfold allowance
  exact ⟨hr.mono (by omega),by omega⟩

end Round
end GI.Quartic.OrdinaryRAM.Regular.Comparison

