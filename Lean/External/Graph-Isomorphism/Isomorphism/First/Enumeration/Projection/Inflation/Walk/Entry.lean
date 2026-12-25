module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Entry
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Terminal comparison on the trivial quotient
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables Formula First ShortRead
open GI.Enumeration.Inflation (capacity enough)

def enumerationEntryProgram (k i : ℕ) : EnumerationEntryProgram k i where
  code := Entry.routine.code (k+3)
  C := Entry.routine.A
  b := 5*Entry.routine.b
  run := by
    intro d hd N t h _ B ht s _ clean
    have hN := t.min_measure.trans h.1.1.1.1
    let j : Entry.Job := ⟨d,N,t,B,ht,by omega⟩
    have hh : high (k+3) (s.set 0 (initial N t B)) :=
      fun u hu => (s.set_other (by omega : u ≠ 0) _).trans (clean u (.inr (by omega)))
    have r := Entry.routine.run (k+3) j _ hh (State.set_here ..)
    rw [State.set_set] at r
    have hc := enough (d := d) i hN
    have hl : (initial N t B).length + 1 ≤ (capacity d i N)^5 :=
      Size.plus (by omega) (initial_bound_enumeration hd h B) (Size.one (by omega : 1 ≤ capacity d i N))
    apply r.mono
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

end GI.RAM.QuarticProjection.Inflation
