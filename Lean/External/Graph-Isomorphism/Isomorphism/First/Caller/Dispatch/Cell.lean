module

public import Isomorphism.First.Caller.Dispatch.Price

@[expose] public section

/-!
# An actual resolver from the two aligned branches

The parent transporter is computed once. The negative case leaves
its tag in place. The positive case tests the arity, dispatches to
the appropriate program and passes through its ordered trace.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Cell

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k d a n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (A : Align) (J : Short deg k r) (L : Long deg k M)

def program (A : Align) (deg : ℕ) (short long : Block) :=
  Block.seq (.basic (First.relocate 0 (bank deg) (A.program (bank deg+30))))
    (ifPresent (Split.program deg short long))

section

variable (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (i j : Fin m) (c : Cells w.baseGroup n)
    (hn : n ≤ (w.firstTable h hf).rows) (hp : (p.children i).action.Primitive)
    (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c)

include hv hc hs in
theorem execute (s : State) (hr : ready deg w h hf s)
    (hw : s.reg 0 = alignInput (w.firstBase h hf) p i j c) :
    let R := w.firstBase h hf
    let D := p.resolve R i j c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn hp (M d hd)
    LocalRun (Resolve.rawPort k w h hf f) (program A deg J.code L.code) s
      (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
      (fee A J L (Orbits.cost w h hf f D)) := by
  dsimp only
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  let h₀ := (by decide : 1 ≤ 5).trans hd
  let D := p.resolve R i j c t h₀ hn hp (M d hd)
  let N := Orbits.cost w h hf f D
  have bound := input_length w h hf p i j c hn hs
    (show (Orbits.bits w h hf).length ≤ N by unfold N Orbits.cost; omega)
  have ha := First.relocate_run 0 (bank deg) _ _ _ _ (A.run _ R p i j c)
    s hw (fun v hv => hr.1.1 v (.inr hv)) (by unfold bank; omega)
  have hb := ha.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound A.b))
  change LocalRun _ _ s (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
    (fee A J L N)
  unfold D
  rw [Split.resolve_eq]
  rw [alignOutput] at hb
  cases hz : transporter R σ i j with
  | none =>
    rw [hz] at hb
    refine (LocalRun.after hb (missing _ s)).mono ?_
    unfold fee
    omega
  | some z =>
    rw [hz] at hb
    let raw := alignedRaw R p i c z.rep
    let Q := Split.continuation R t h₀ p i c z.rep hn hp (M d hd)
    have he := Split.switch_run J L hd w h hf f hv p i c z.rep hn hp hc hs _
      (hr.set raw) (State.set_here ..)
    dsimp only at he
    rw [State.set_set] at he
    have hcost : Orbits.cost w h hf f Q + raw.length + Split.allowance R t p i a ≤
        N + rawBound A N := by
      unfold N D
      rw [Split.resolve_eq,hz]
      exact continuation_cost A w h hf p i j c f z.rep hn hs z hz rfl Q a
    have hq := he.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost (Split.exponent J L)))
    refine (LocalRun.after hb (present hq)).mono ?_
    unfold fee
    omega

end

def build : Cell deg k M where
  code := program A deg J.code L.code
  A := (price A J L).choose
  b := (price A J L).choose_spec.choose
  run := by
    intro d hd w h hf f hv n m ρ σ p c hn hp _ _ hc hs i j R D s hr hsav hw
    exact (execute A J L hd w h hf f hv p i j c hn (hp i) hc hs s ⟨hr,hsav⟩ hw).mono
      ((price A J L).choose_spec.choose_spec _ (by unfold Orbits.cost; omega))

end GI.Graph.FirstPlans.Frame.Layers.Cell
