module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Uniform
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Actual

@[expose] public section

/-!
# Interface of the initial comparison blocks

The initial comparison is the remaining operation before the two
ordinary restorations. It runs with a saved root. Its specification
requires the actual initial answer and both exact traces, and prices
the transmitted state together with execution of the comparison.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Start {a : Site} (p : Plan a) (r : Routine) (k limit N : ℕ) : Prop where
  length : (p.state p.start).length ≤ r.fee N
  run : Run a.visible a.P a.f a.node k a.d r.code p.root (p.state p.start)
    p.children p.external (space limit p.root.length) (r.fee N)

structure Starts (a : Site) (e t : Routine) (k limit N : ℕ) : Prop where
  first : ∀ w, Remaining.rows w ∈ a.path → Start (Early.plan a w) e k limit N
  direct : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path →
    Start (Late.direct a w).plan t k limit N
  copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path →
    Start (Late.copy a z w).plan t k limit N

theorem Costs.ready {a : Site} {p : Plan a} {r : Script} {k limit N : ℕ}
    (c : Costs) (ex : Exit.Engine) (h : r.Correct p.dialogue k a.d)
    (hn : Capacity a.d N) (hr : p.root.length ≤ c.root N)
    (hq : ∀ i ∈ p.path, (p.dialogue.response i).length ≤ c.reply N)
    (hx : ∀ i ∈ p.path, (p.exit i).Prepared ex k N)
    (hs : Start p c.start k limit N) :
    Ready p (c.engine r) ex k limit N := by
  have hN := (by decide : 1 ≤ 2).trans hn.two
  exact ⟨c.prepared h p.start hn hr hs.length hq,
    hs.run.weaken le_rfl (c.initial r hN),hx⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison

