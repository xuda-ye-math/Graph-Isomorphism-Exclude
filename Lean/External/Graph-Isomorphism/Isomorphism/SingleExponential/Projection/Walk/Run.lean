module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Run
public import Isomorphism.SingleExponential.Projection.Walk.Bounds
public import Isomorphism.SingleExponential.Projection.Walk.Cycle
public import Isomorphism.SingleExponential.Projection.Walk.Interface
public import Isomorphism.SingleExponential.Projection.Walk.Layer
public import Isomorphism.SingleExponential.Projection.Walk.Select
public import Isomorphism.SingleExponential.Projection.Walk.Setup

public import Isomorphism.SingleExponential.Projection.Walk.Close

@[expose] public section

/-!
# The complete layered computation on the original capped word
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula ShortRead.Second
open GI.SingleExponential.Inflation (capacity enough outcome)

open GI.RAM.QuarticProjection.Inflation.Walk (Next Open pow_poly)

variable {main : GI.CFSG.Factors} {k i e d N : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    (P : PlanProgram (k+1) i) (K : Open k) (E : EntryProgram (k+2) i)
    (L : Next k) (D : StepProgram main (k+2) i e A) (F : Closing k)

def code : Program := .seq (setup P K E) (.seq (cycle L D) F.code)

def cost (n : ℕ) := 1 + startCost P K E n + (1 + cycleCost L D n + F.cost (n^10))

theorem polynomial : Poly (cost P K E L D F) :=
  ((Poly.const 1).add (startPoly P K E)).add (((Poly.const 1).add (cyclePoly L D)).add
    (F.poly.comp (pow_poly 10)))

theorem run (hd : 5 ≤ d) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (s : State) (hs : s.reg 26 = Codec.nat.put d)
    (hc : Clean k s) :
    RunsTo (code P K E L D F) (s.set 0 (capped N t))
     (s.set 0 (answer t (t.finishPairs (outcome main hd h he (A d) e).data)))
     (cost P K E L D F (capacity d i N)) := by
  let z := outcome main hd h he (A d) e
  have h₂ : 2 ≤ capacity d i N :=
    (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1))
  have h₀ := setup_run P K E hd h he s hs hc
  have h₁ := cycle_run L D hd h he (B := Slice.start t.J) le_rfl (chain t) s hs hc
  have hz : ShortAt z := fun _ hx =>
    GI.SingleExponential.Inflation.walk_length main hd h he (A d) e
     (B := Slice.start t.J) le_rfl (chain t) hx
  have h₂' := F.run N t z.data s ((capacity d i N)^10) hc
    (Size.up h₂ (capped_bound h) (by decide)) (pair_bound h _ z hz)
  exact h₀.seq (h₁.seq h₂')

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk
