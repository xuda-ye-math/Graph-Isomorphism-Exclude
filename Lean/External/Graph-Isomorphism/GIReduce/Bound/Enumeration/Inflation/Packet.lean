module

public import GIReduce.Bound.Enumeration.Inflation.Scale
public import GIReduce.Bound.Enumeration.Window.Price
public import GIReduce.Bound.Inflation.Prepare
public import GITheory.FPT.Estimates

@[expose] public section

/-!
# A diagonal test on the coordinates recovered from a chief step

The action uses the numbered simple group only below the sparse threshold.
Above it the recognition procedure returns the natural action on letters.
We use the same auxiliary degree as the original inflation construction.
-/

noncomputable section

namespace GI.Enumeration.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

def orderPower := max 17408 ((2 * GI.CFSG.rootExponent)^2)

def packetExponent (k : ℕ) := Inflated.capacityExponent k orderPower

def directExponent (k e : ℕ) := Window.directExponent (Inflated.exponentNeeded k orderPower) e

variable {d k N : ℕ} {t : TopQuestion d} {B U : Slice t.J}
    (main : GI.CFSG.Factors) (hd : 5 ≤ d) (w : PerfectStep B U)

abbrev action := (w.recover hd (show ExceptionalOrder.{0} d orderPower from main.aut.order)).1

abbrev request (N : ℕ) (z : GeneratorCoset (t.Source × t.Source)) :=
  Inflated.request (action main hd w) z N

variable (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (z : GeneratorCoset (t.Source × t.Source))

include hd h in
theorem packet_bound : Inflated.capacity d k orderPower N ≤ (capacity d k N)^packetExponent k :=
  (Inflated.capacity_bound hd ((by decide : 2 ≤ 16).trans (t.min_measure.trans h.1))).trans
    (Nat.pow_le_pow_left (ordinary_le hd k N) _)

include h he

theorem charge_bound (e : ℕ) :
    (Window.solve e (request main hd w N z)).2 ≤ (capacity d k N)^directExponent k e :=
  (GI.Faithful.Window.priced GI.Faithful.Window.Bridge.algorithm e _ Window.string_priced
    (Inflated.large hd N) (Inflated.test_bound t (action main hd w) h he z)).trans
    (Nat.pow_le_pow_left ((Inflated.single_bound
      ((by decide : 2 ≤ 16).trans (t.min_measure.trans h.1))).trans (ordinary_le hd k N)) _)

theorem reply_bits (r : (request main hd w N z).Reply) (hr : (request main hd w N z).Good r) :
    ((request main hd w N z).encodeReply r).length ≤ (capacity d k N)^(packetExponent k * 5) := by
  rw [pow_mul]
  exact (Inflated.reply_bits h he (action main hd w) z r hr).trans
    (Nat.pow_le_pow_left (packet_bound hd h) _)

end GI.Enumeration.Inflation
