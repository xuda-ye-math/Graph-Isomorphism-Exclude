module

public import Isomorphism.SingleExponential.Projection.Linear.Loop
public import Isomorphism.SingleExponential.Projection.Walk.Bounds
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Charging the elementary comparison to the inflation capacity
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear.Job

open GI.SingleExponential.Inflation (enough)

variable {i k : ℕ} {α : Type} (x : α → Job i)

theorem priced (leaf : HasLeaf (k+2) x) :
    ∃ (code : Program) (C b : ℕ), ∀ a (s : State),
      s.reg 26 = Codec.nat.put (x a).d → Clean k s →
      RunsTo code (s.set 0 (x a).input) (s.set 0 (x a).output) (C * (x a).budget^b) := by
  obtain ⟨code,f,hf,run⟩ := execute x leaf
  obtain ⟨C,b,hb⟩ := GI.RAM.QuarticProjection.Inflation.Walk.priced (hf.comp (GI.RAM.QuarticProjection.Inflation.Walk.pow_poly 12))
  refine ⟨code,C,b,?_⟩
  intro a s hd hs
  have hp : 1 ≤ (x a).budget := (by decide : 1 ≤ 16).trans
    (enough (d := (x a).d) i ((x a).t.min_measure.trans (x a).h.1))
  have hw := payload_bound (x a).h (x a).B (x a).U (x a).z (x a).hz
  exact (run a ((x a).budget^12) (Nat.le_self_pow (by decide) _) hw s hd hs).mono
    (hb (x a).budget hp)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear.Job
