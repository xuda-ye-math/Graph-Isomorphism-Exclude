module

public import GIReduce.Bound.LogSquared.Wide.StairCost

@[expose] public section

/-!
# Sending a partly reduced top

There is one request regardless of the number of affordable layers.
The reply is truncated before returning through the layers, so the
cost statement holds even for replies outside the specification.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Stair
open GI.Faithful GI.Bound GI.Faithful.Ordinary GI.Faithful.Layer
variable {d w p e : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (h : Fits F hd c) (e : ℕ)

def query : Query (fun y : Packet F c w => y.val.Reply) j.Reply :=
  .ask (packet F hd hc hp h) fun z =>
    let t := j.single hd
    let r := t.fromTop (route F hd) ((question F hd).read z)
    .charge (fee F hd e r.visits) (.done (j.recoverSingle hd (t.finishPairs r)))

variable (f : ∀ y : Packet F c w, y.val.Reply)

theorem correct (hf : ∀ y ∈ (query F hd hc hp h e).requests f, y.val.Good (f y)) :
    j.Good ((query F hd hc hp h e).run f) := by
  have hx := hf (packet F hd hc hp h) (List.mem_cons_self ..)
  exact j.recoverSingle_good hd _ ((j.single hd).fromTop_good (route F hd)
    ((question F hd).read_good _ hx).1).1

def exponent := max 1 (5*(packetExponent*3))+1

private theorem transfer {n m b x : ℕ} (hx : x+2 ≤ b^3)
    (hb : b ≤ m^packetExponent) (hm : m ≤ n^5) (hn : 2 ≤ n) (hd : d+2 ≤ n) :
    d+2+x ≤ n^exponent := by
  have hs := (Nat.le_add_right x 2).trans (hx.trans (Nat.pow_le_pow_left hb 3))
  rw [← pow_mul] at hs
  have hz := hs.trans (Nat.pow_le_pow_left hm _)
  rw [← pow_mul] at hz
  exact GI.Tables.Size.plus hn (GI.Tables.Size.one hd) hz

theorem priced (hj : j.Compact) :
    (query F hd hc hp h e).localCost f ≤ LogSquaredBudget e (price e) j.measure d ∧
    ((query F hd hc hp h e).requests f).length ≤ 1 ∧
    ∀ y ∈ (query F hd hc hp h e).requests f, d+2+y.val.sourceDegree ≤
      (d+2+j.degree)^exponent := by
  refine ⟨?_,le_rfl,?_⟩
  · simp only [query,Query.localCost,Nat.add_zero]
    exact bound F hd e ((j.single hd).fromTop_visits _ _)
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact transfer (question F hd).pureTop.source_le (length F hd)
    ((j.compressed_size hj).trans (Nat.pow_le_pow_left (by omega) _)) (by omega) (by omega)

end GI.LogSquared.Wide.Stair
