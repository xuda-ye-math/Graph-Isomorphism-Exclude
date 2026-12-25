module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Setup
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Schedule

@[expose] public section

/-!
# Starting the reverse walk at its computed terminal slice
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula
open GI.Faithful.Inflated (Chain entry)
open GI.Enumeration.Inflation (capacity enough)

variable {k i d N : ℕ} {t : TopQuestion d}
    (P : EnumerationPlanProgram (k+1) i) (K : Open k) (E : EnumerationEntryProgram (k+2) i)

def enumerationSetup : Program := .seq (copy 0 (saved k) 1) (.seq P.code (.seq K.code E.code))

def enumerationStartCost (n : ℕ) :=
  1 + (13*n^2+3) + (1 + P.C*n^P.b + (1+K.cost (n^6)+E.C*n^E.b))

theorem enumerationStartPoly : Poly (enumerationStartCost P K E) :=
  ((Poly.const 1).add (((Poly.const 13).mul (pow_poly 2)).add (Poly.const 3))).add
    (((Poly.const 1).add ((Poly.const P.C).mul (pow_poly P.b))).add
      (((Poly.const 1).add (K.poly.comp (pow_poly 6))).add ((Poly.const E.C).mul (pow_poly E.b))))

theorem setup_run_enumeration (hd : 5 ≤ d) (h : BeyondPowers i N t) (he : t.J.cyclicLifts = [])
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s) :
    RunsTo (enumerationSetup P K E) (s.set 0 (capped N t))
      (active k s (capped N t) (schedule (chain N t)) (launch t (chain N t)))
      (enumerationStartCost P K E (capacity d i N)) := by
  let Q := chain N t
  let x := capped N t
  let n := capacity d i N
  have hn : 2 ≤ n := (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1.1.1.1))
  have h₀ := Wide.save s x hc
  have h₁ := P.run d hd N t h he (held k s x)
    ((s.set_other (by unfold saved; omega : 26 ≠ saved k) _).trans hs) (Wide.reserved hc x)
  have h₂ := K.run s x (slice (terminal Q).val) (schedule Q) (n^6) (base_mem hc)
    (hc _ (.inr (by unfold queue; omega))) (Size.up hn (capped_bound_enumeration hd h) (by decide))
    (by rw [← schedule_eq]; exact plan_bound_enumeration hd h Q)
  rw [← schedule_eq] at h₂
  have h₃ := E.run d hd N t h he (terminal Q).val (terminal Q).property
    ((held k s x).set (queue k) (schedule Q))
    (keep_degree hs _ _) (protected_state hc _ _)
  have hr := (h₀.mono (show 13*x.length+3 ≤ 13*n^2+3 from
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (capped_bound_enumeration hd h)) _)).seq (h₁.seq (h₂.seq h₃))
  exact hr

end GI.RAM.QuarticProjection.Inflation.Walk
