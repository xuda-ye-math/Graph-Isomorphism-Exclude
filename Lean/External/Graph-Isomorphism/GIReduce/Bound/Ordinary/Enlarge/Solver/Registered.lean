module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Root
public import GIReduce.Bound.Ordinary.Canonical.Registered

@[expose] public section

/-!
# A registered structural solver from local mixed steps

This adapter uses a separate set of local prices. It multiplies the
work and call bounds by the proved visit polynomial only after the
well-founded recursion has been assembled.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Tasks GI.Height GI.Simple

namespace Frame.Execution

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules} (A : F.Execution c)

def widen (z : F.Request c) : F.Request c.aggregate :=
  ⟨z.val,z.property.bits,z.property.top,z.property.degree,z.property.index⟩

noncomputable def expand : Query (fun z : F.Request c.aggregate => z.val.Reply) j.Reply :=
  Query.reindex widen A.run

variable (f : ∀ z : F.Request c.aggregate, z.val.Reply)

theorem expand_correct (hc : A.program.Correct (fun z y => z.val.Good y))
    (hf : ∀ z ∈ A.expand.requests f, z.val.Good (f z)) :
    j.Good (A.expand.run f) := by
  have hr := Query.reindex_run widen f A.run
  have hm := Query.reindex_requests widen f A.run
  exact hr.symm ▸ A.correct _ hc
    (fun z hz => hf (widen z) (hm.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem expand_priced (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hb : A.program.Balanced)
    (hp : A.program.Priced (c.prices.work.eval (Scales.mk d).F j.measure)
      (c.prices.calls.eval (Scales.mk d).P j.measure)) :
    Query.Within (fun z => z.val.measure) f A.expand
      (c.aggregate.prices.limits (Scales.mk d) j.measure) :=
  Query.reindex_within widen f (bits := fun z => z.val.measure)
    (A.priced _ main estimates hb hp)

end Frame.Execution

namespace Exact

universe u v

variable {a d : ℕ} (c : Rules) (hd : 5 ≤ d) (ord : ExceptionalOrder.{0} d a)

/-- The hypotheses are about a single expansion with arbitrary
callbacks, not correctness or pricing of a recursive solver. -/
structure Schedule where
  build : ∀ (j : Internal d) (F : Frame j) (R : F.Register),
    (∀ i k, F.lift i k = R.lift i k) → F.Exact → Matching.Blocked F hd c.aggregate ord →
      Frame.Execution.{u,v} F c
  correct : ∀ j F R hr hx h, (build j F R hr hx h).program.Correct (fun z y => z.val.Good y)
  balanced : ∀ j F R hr hx h, (build j F R hr hx h).program.Balanced
  priced : ∀ j F R hr hx h, (build j F R hr hx h).program.Priced
    (c.prices.work.eval (Scales.mk d).F j.measure) (c.prices.calls.eval (Scales.mk d).P j.measure)

namespace Schedule

variable {c hd ord} (S : Schedule c hd ord)

noncomputable def registered : Registered c.aggregate d hd ord where
  expand j F R hr hx h := (S.build j F R hr hx h).expand

theorem registered_correct : S.registered.Correct :=
  fun j F R hr hx h f => (S.build j F R hr hx h).expand_correct f (S.correct j F R hr hx h)

theorem registered_priced (main : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) : S.registered.Priced :=
  fun j F R hr hx h f => (S.build j F R hr hx h).expand_priced f main estimates
    (S.balanced j F R hr hx h) (S.priced j F R hr hx h)

end Schedule

end Exact

end GI.Faithful.Ordinary
