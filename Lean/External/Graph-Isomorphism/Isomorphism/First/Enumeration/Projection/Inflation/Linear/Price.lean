module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Price
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Dispatch
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Job
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Loop
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds

@[expose] public section

/-!
# Charging the elementary comparison to the inflation capacity
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear.Job

open GI.Enumeration.Inflation (enough)

variable {i k : ℕ} {α : Type} (x : α → Job i)

theorem enumerationPriced (leaf : EnumerationHasLeaf (k+2) x) :
    ∃ (code : Program) (C b : ℕ), ∀ a (s : State),
      s.reg 26 = Codec.nat.put (x a).d → Clean k s →
      RunsTo code (s.set 0 (x a).input) (s.set 0 (x a).output) (C * (x a).enumerationBudget^b) := by
  obtain ⟨code,f,hf,run⟩ := enumerationExecute x leaf
  obtain ⟨C,b,hb⟩ := Walk.priced (hf.comp (Walk.pow_poly 12))
  refine ⟨code,C,b,?_⟩
  intro a s hd hs
  have hp : 1 ≤ (x a).enumerationBudget := (by decide : 1 ≤ 16).trans
    (enough (d := (x a).d) i ((x a).t.min_measure.trans (x a).h.1.1.1.1))
  have hw := payload_bound_enumeration (x a).hd (x a).h (x a).B (x a).U (x a).z (x a).hz
  exact (run a ((x a).enumerationBudget^12) (Nat.le_self_pow (by decide) _) hw s hd hs).mono
    (hb (x a).enumerationBudget hp)

end GI.RAM.QuarticProjection.Inflation.Linear.Job
