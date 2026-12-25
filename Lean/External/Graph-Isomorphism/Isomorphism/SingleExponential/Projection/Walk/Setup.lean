module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Setup
public import Isomorphism.SingleExponential.Projection.Walk.Bounds
public import Isomorphism.SingleExponential.Projection.Walk.Interface
public import Isomorphism.SingleExponential.Projection.Walk.Schedule

@[expose] public section

/-!
# Starting the reverse walk at its computed terminal slice
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula
open GI.Faithful.Inflated (Chain entry)
open GI.SingleExponential.Inflation (capacity enough)

open GI.RAM.QuarticProjection.Inflation.Walk (Open saved queue held active base_mem protected_state keep_degree pow_poly launch)

variable {k i d N : ℕ} {t : TopQuestion d}
    (P : PlanProgram (k+1) i) (K : Open k) (E : EntryProgram (k+2) i)

def setup : Program := .seq (copy 0 (saved k) 1) (.seq P.code (.seq K.code E.code))

def startCost (n : ℕ) :=
  1 + (13*n^2+3) + (1 + P.C*n^P.b + (1+K.cost (n^6)+E.C*n^E.b))

theorem startPoly : Poly (startCost P K E) :=
  ((Poly.const 1).add (((Poly.const 13).mul (pow_poly 2)).add (Poly.const 3))).add
    (((Poly.const 1).add ((Poly.const P.C).mul (pow_poly P.b))).add
     (((Poly.const 1).add (K.poly.comp (pow_poly 6))).add ((Poly.const E.C).mul (pow_poly E.b))))

def chain (t : TopQuestion d) :=
  Chain.build 0 (Slice.start t.J) le_rfl

theorem setup_run (hd : 5 ≤ d) (h : SmallIndex i N t) (he : t.J.cyclicLifts = [])
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s) :
    RunsTo (setup P K E) (s.set 0 (capped N t))
     (active k s (capped N t) (schedule (chain t)) (launch t (chain t)))
     (startCost P K E (capacity d i N)) := by
  let Q := chain t
  let x := capped N t
  let n := capacity d i N
  have hn : 2 ≤ n := (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1))
  have h₀ := Wide.save s x hc
  have h₁ := P.run d hd N t h he (held k s x)
    ((s.set_other (by unfold saved; omega : 26 ≠ saved k) _).trans hs) (Wide.reserved hc x)
  have h₂ := K.run s x (slice (terminal Q).val) (schedule Q) (n^6) (base_mem hc)
    (hc _ (.inr (by unfold queue; omega))) (Size.up hn (capped_bound h) (by decide))
    (by rw [← schedule_eq]; exact plan_bound h Q)
  rw [← schedule_eq] at h₂
  have h₃ := E.run d hd N t h he (terminal Q).val (terminal Q).property
    ((held k s x).set (queue k) (schedule Q))
    (keep_degree hs _ _) (protected_state hc _ _)
  have hr := (h₀.mono (show 13*x.length+3 ≤ 13*n^2+3 from
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (capped_bound h)) _)).seq (h₁.seq (h₂.seq h₃))
  exact hr

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk
