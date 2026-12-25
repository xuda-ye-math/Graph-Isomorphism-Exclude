module

public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Program
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Compilation of the normal generator plan
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open Formula First GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Enumeration.Inflation (capacity enough)

namespace Plan

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem enumerationRun (k i d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (s : State) (hs : Clean k s) :
    RunsTo (routine.code (k+3)) (s.set 0 (capped N t))
      (s.set 0 (plan (Inflated.Chain.build (allowance d N) (Slice.start t.J) le_rfl)))
      (routine.A * (capacity d i N)^(3*routine.b)) := by
  have hh : high (k+3) (s.set 0 (capped N t)) :=
    fun j hj => (s.set_other (by omega : j ≠ 0) _).trans (hs j (.inr (by omega)))
  have r := routine.run (k+3) ⟨d,N,t⟩ _ hh (State.set_here ..)
  rw [State.set_set] at r
  have hC : 16 ≤ capacity d i N := enough i (t.min_measure.trans h.1.1.1.1)
  have hp : (capped N t).length + 1 ≤ (capacity d i N)^3 :=
    Size.plus (by omega) (capped_bound_enumeration hd h) (Size.one (by omega : 1 ≤ capacity d i N))
  apply r.mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

end Plan

def enumerationPlanProgram (k i : ℕ) : EnumerationPlanProgram k i where
  code := Plan.routine.code (k+3)
  C := Plan.routine.A
  b := 3*Plan.routine.b
  run d hd N t h _ s _ hs := Plan.enumerationRun k i d hd N t h s hs

end GI.RAM.QuarticProjection.Inflation
