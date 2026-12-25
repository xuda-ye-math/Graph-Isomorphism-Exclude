module

public import GIReduce.Bound.Ordinary.Enlarge.Paths.Transfer

@[expose] public section

/-!
# Adaptive promotion from a descendant frame to the root

The underlying short requests and answers never change. All
semantics and costs are transported on the visited trace alone.
-/

namespace GI.Faithful.Ordinary.Frame.Scope

open GI.Bound

universe w

variable {d : ℕ} {j u : Internal d} {F : Frame j} {H : Frame u} {p : Monomial}
    (s : F.Scope H p) {c : Rules} {α : Type w}
    (t : Query (fun z : H.Request c => z.val.Reply) α)
    (f : ∀ z : F.Request (c.atRoot p), z.val.Reply)

def promote : Query (fun z : F.Request (c.atRoot p) => z.val.Reply) α :=
  Query.reindex (s.rename c) t

def restrict (z : H.Request c) : z.val.Reply := f (s.rename c z)

theorem run : (s.promote t).run f = t.run (s.restrict f) :=
  Query.reindex_run (s.rename c) f t

theorem cost : (s.promote t).localCost f = t.localCost (s.restrict f) :=
  Query.reindex_cost (s.rename c) f t

theorem trace : (s.promote t).requests f = (t.requests (s.restrict f)).map (s.rename c) :=
  Query.reindex_requests (s.rename c) f t

theorem length : ((s.promote t).requests f).length = (t.requests (s.restrict f)).length := by
  rw [s.trace,List.length_map]

theorem correct {good : α → Prop}
    (ht : (∀ z ∈ t.requests (s.restrict f), z.val.Good (s.restrict f z)) →
      good (t.run (s.restrict f)))
    (hf : ∀ z ∈ (s.promote t).requests f, z.val.Good (f z)) :
    good ((s.promote t).run f) := by
  rw [s.run]
  rw [s.trace] at hf
  exact ht fun z hz => hf (s.rename c z) (List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem priced (hd : 2 ≤ d)
    (ht : Query.Within (fun z => z.val.measure) (s.restrict f) t
      (c.prices.limits (Scales.mk d) u.measure)) :
    Query.Within (fun z => z.val.measure) f (s.promote t)
      ((c.atRoot p).prices.limits (Scales.mk d) j.measure) := by
  obtain ⟨hw,hc,hb⟩ := Query.reindex_within (s.rename c) f (bits := fun z => z.val.measure) ht
  refine ⟨hw.trans ?_,hc.trans ?_,fun z hz => z.property.bits⟩
  · change c.prices.work.eval (Scales.mk d).F u.measure ≤
      (c.prices.work.substitute p.asWork).eval (Scales.mk d).F j.measure
    rw [Monomial.substitute_eval]
    exact c.prices.work.mono_size _ (s.measure.trans (p.work_eval hd _))
  change c.prices.calls.eval (Scales.mk d).P u.measure ≤
    (c.prices.calls.substitute p).eval (Scales.mk d).P j.measure
  rw [Monomial.substitute_eval]
  exact c.prices.calls.mono_size _ s.measure

end GI.Faithful.Ordinary.Frame.Scope
