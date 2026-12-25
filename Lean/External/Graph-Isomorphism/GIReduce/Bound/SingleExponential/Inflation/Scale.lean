module

public import GITheory.Bound.SingleExponential.Scale
public import GIReduce.Bound.Enumeration.Inflation.Chief

@[expose] public section

/-!
# Fresh capacities for the normal series and the diagonal problem

The numbered lists use the order of the matched section only below
the existing sparse cutoff. The large case uses its natural letters.
The common capacity pays for explicit words using the original input
size throughout the walk.
-/

namespace GI.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple
export GI.Enumeration.Inflation (orderPower action request directExponent chief chief_length)

variable {d k N : ℕ} {t : TopQuestion d} {B U : Slice t.J}

def reserve (d N : ℕ) := workScale d * N

def base (d N : ℕ) := workScale d * N ^ 26

def capacity (d k N : ℕ) := base d N ^ (k + 5)

theorem base_le (d k N : ℕ) : base d N ≤ capacity d k N :=
  Nat.le_self_pow (by omega) _

theorem reserve_le (d k N : ℕ) : reserve d N ≤ capacity d k N :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 26 ≠ 0) N)).trans (base_le _ _ _)

theorem parameter_le (k : ℕ) (hN : 16 ≤ N) : workScale d ≤ capacity d k N :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < N by omega))).trans (base_le _ _ _)

theorem size_le (d k N : ℕ) : N ≤ capacity d k N :=
  (Nat.le_self_pow (by decide : 26 ≠ 0) N).trans
    ((Nat.le_mul_of_pos_left _ (work_pos d)).trans (base_le _ _ _))

theorem enough (k : ℕ) (hN : 16 ≤ N) : 16 ≤ capacity d k N :=
  hN.trans (size_le _ _ _)

theorem measure_le (h : t.measure ≤ N) : t.measure ^ 26 ≤ capacity d k N :=
  (Nat.pow_le_pow_left h _).trans ((Nat.le_mul_of_pos_left _ (work_pos d)).trans (base_le _ _ _))

theorem grow (h : t.measure ≤ N) {x j b : ℕ} (hx : x ≤ t.measure ^ j) (he : j ≤ 26 * b) :
    x ≤ (capacity d k N) ^ b := by
  apply le_trans _ (Nat.pow_le_pow_left (measure_le h) b)
  rw [← pow_mul]
  exact Size.up ((by decide : 2 ≤ 16).trans t.min_measure) hx he

theorem normal_bits (h : t.measure ≤ N) (B : Slice t.J) :
    B.generatorBits.length ≤ capacity d k N := by
  have hd := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  exact (Size.up h₂ (B.generators_size h₂ (by omega)) (by decide)).trans (measure_le h)

theorem single_bound (hN : 16 ≤ N) :
    (Inflated.scale d N).W ≤ capacity d k N := by
  apply le_trans _ (base_le _ _ _)
  change 2 ^ (d + Nat.clog 2 N) ≤ 2 ^ d * N ^ 26
  rw [Nat.pow_add]
  apply Nat.mul_le_mul_left
  refine (Binary.pow_clog_le (by omega : 1 < N)).trans ?_
  apply (Nat.mul_le_mul_right N (show 2 ≤ N by omega)).trans
  rw [← sq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem request_bound (hd : 5 ≤ d) (hN : 16 ≤ N) :
    (Inflated.scale d N).P ≤ (capacity d k N) ^ 64 :=
  ((Inflated.scale d N).P_le_W_pow ((by decide : 2 ≤ 5).trans (Inflated.large hd N))).trans
    (Nat.pow_le_pow_left (single_bound hN) _)

noncomputable def packetExponent (k : ℕ) := 64 * (Inflated.exponentNeeded k orderPower + 2)

theorem packet_bound (hd : 5 ≤ d) (hN : 16 ≤ N) :
    ceiling (Inflated.degree d N) (Inflated.exponentNeeded k orderPower) + 2 ≤
      (capacity d k N) ^ packetExponent k := by
  have h₂ : 2 ≤ capacity d k N := (by decide : 2 ≤ 16).trans (enough k hN)
  have hz := Nat.pow_le_pow_left (request_bound (k := k) hd hN)
    (Inflated.exponentNeeded k orderPower + 1)
  rw [← pow_mul] at hz
  exact Size.up h₂ (Size.plus h₂ hz (Size.one h₂)) (by unfold packetExponent; omega)

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (w : PerfectStep B U)
    (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (z : GeneratorCoset (t.Source × t.Source))

include h he

theorem charge_bound (e : ℕ) :
    (GI.Enumeration.Window.solve e (request main hd w N z)).2 ≤
      (capacity d k N) ^ directExponent k e :=
  (GI.Faithful.Window.priced GI.Faithful.Window.Bridge.algorithm e _
    GI.Enumeration.Window.string_priced (Inflated.large hd N)
    (Inflated.test_bound t (action main hd w) h he z)).trans
    (Nat.pow_le_pow_left (single_bound (t.min_measure.trans h.1)) _)

theorem degree_bound :
    (request main hd w N z).degree + 2 ≤ (capacity d k N) ^ packetExponent k :=
  (Nat.add_le_add_right (Inflated.test_bound t (action main hd w) h he z) 2).trans
    (packet_bound hd (t.min_measure.trans h.1))

theorem request_bits :
    (request main hd w N z).measure ≤ (capacity d k N) ^ (packetExponent k * 5) := by
  rw [pow_mul]
  exact (Inflated.test_size (Inflated.number t (action main hd w) N)
    (Inflated.image t (action main hd w)) z).trans
    (Nat.pow_le_pow_left (degree_bound main hd w h he z) _)

theorem reply_bits (r : (request main hd w N z).Reply) (hr : (request main hd w N z).Good r) :
    ((request main hd w N z).encodeReply r).length ≤ (capacity d k N) ^ (packetExponent k * 5) := by
  rw [pow_mul]
  exact ((request main hd w N z).reply_size r hr).trans
    (Nat.pow_le_pow_left (degree_bound main hd w h he z) _)

end GI.SingleExponential.Inflation
