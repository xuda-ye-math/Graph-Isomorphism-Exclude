module

public import Isomorphism.First.Caller.Dispatch.Repack

@[expose] public section

/-!
# The overflow continuation

An overflow has no search reply to read. The aligned word is passed
directly to the primitive service. Its own correctness theorem bounds
the returned generator list before the explicit final compression.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.ResidualBlock

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {a deg k d : ℕ} {r : Rates} {M : Orbits.Services r a}
    (B : ResidualBlock deg k M)

def codeAfter (deg : ℕ) (service : Block) := Block.seq service (.basic (Repack.build deg).program)

def factor := 1 + B.A + (Repack.build deg).A
def exponent := max B.b (Repack.build deg).b

theorem price {N : ℕ} (hN : 0 < N) :
    1 + B.A*N^B.b + (Repack.build deg).A*N^(Repack.build deg).b ≤
      B.factor * N^B.exponent := by
  rw [factor,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ hN)
    (Orbits.scale le_rfl hN (le_max_left _ _))) (Orbits.scale le_rfl hN (le_max_right _ _))

theorem after_run (hd : 5 ≤ d) (hm : (M d hd).Correct) (w : Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) a) (hx : x.Valid)
    (s : State) (hr : ready deg w h hf s)
    (hw : s.reg 0 = alignedRaw (w.firstBase h hf) x.p x.a x.c x.u) :
    let R := w.firstBase h hf
    let t := w.firstTable h hf
    let D := ((M d hd).expand R t x).bind fun z => .done (shrink R z)
    let N := longCost a w h hf f D (alignedRaw R x.p x.a x.c x.u)
    LocalRun (Resolve.rawPort k w h hf f) (codeAfter deg B.code) s
      (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f) (B.factor * N^B.exponent) := by
  intro R t D N
  let Q := (M d hd).expand R t x
  have hq := B.run d hd w h hf f hv x hx s hr hw
  have hc := (hm R t x f hx (fun q _ => hv q)).2
  have he : N = longCost a w h hf f Q (alignedRaw R x.p x.a x.c x.u) := by
    simp only [N,D,Q,longCost,Orbits.cost,Query.localCost_bind,Query.requests_bind,
      Query.localCost,Query.requests,Nat.add_zero,List.append_nil]
  have hN : (Orbits.bits w h hf).length+2 ≤ N := by unfold N longCost Orbits.cost; omega
  have ho := (Repack.build deg).run w h hf (Q.run f) hc _ (hr.set _) (State.set_here ..) N hN
  rw [State.set_set] at ho
  have ht := hq.before ho
  simp only [D,Query.run_bind,Query.run,Query.requests_bind,Query.requests,List.append_nil]
  refine ht.mono (le_trans ?_ (B.price (show 0 < N by omega)))
  rw [he]

end GI.Graph.FirstPlans.Frame.Layers.ResidualBlock
