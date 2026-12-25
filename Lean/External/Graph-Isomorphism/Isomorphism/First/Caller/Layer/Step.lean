module

public import Isomorphism.First.Caller.Layer.Price

@[expose] public section

/-!
# Executing one nontrivial deterministic layer

The row-closure algorithm sees exactly the lower packet. Its output
is consumed by the complete matrix traversal. The next marker uses
the new row count, while the full orbit frame stays unchanged.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Level GI.RAM.First.Sweep GI.Tables

variable {deg k a d n N : ℕ} {r : Rates} {M : Orbits.Services r a}
    (P : Prepare) (B : Stage deg k M)
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

theorem space {s : State} (hs : Orbits.Ready w h hf deg s) : First.high (deg+4) s :=
  fun i hi => hs.1.1 i (.inr hi)

variable (ρ : RightAction w.baseGroup (Fin n)) (c : Cells w.baseGroup n)
    (hn : n ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    (hN : (Orbits.bits w h hf).length+16 ≤ N)

include hn hs hN in
theorem mark_run (s : State) (hr : Orbits.Ready w h hf deg s)
    (hw : s.reg 0 = (packet (w.firstBase h hf) ρ c).encode) :
    RunsTo (marker.code (deg+4)) s (s.set 0 (marked (packet (w.firstBase h hf) ρ c)))
      (marker.A * N^exponent P B) := by
  have hl := packet_length w h hf c ρ hn hs hN
  exact (marker.run _ _ s (space w h hf hr) hw).mono
    (mark_fee P B (by omega) (by omega))

include hv hn hs hN in
theorem step_run (h₂ : 2 ≤ n) (ht : ρ.Transitive) (hc : Compatible ρ (entries c))
    (s : State) (hr : Orbits.Ready w h hf deg s) :
    let R := w.firstBase h hf
    let p := Least.layer ρ R.gens R.generated h₂
    let σ := Least.action ρ R.gens R.generated h₂
    let hp := Least.primitive ρ R.gens R.generated h₂ ht
    let D := p.advance R c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn hp (M d hd)
    cost w h hf f D ≤ N →
    LocalRun (Resolve.rawPort k w h hf f) (body deg (prep P deg) B.code)
      (s.set 0 (marked (packet R ρ c))) (s.set 0 (marked (packet R σ (D.run f))))
      (D.requests f) (levelWork P B N - 1) := by
  intro R p σ hp D hD
  have h₀ : 0 < N := by omega
  have h₁ := pop_run (decide (1 < n)) (packet R ρ c).encode s
  have hu := hr.set (.inl rfl) (packet R ρ c).encode
  have hl := packet_length w h hf c ρ hn hs hN
  change (packet R ρ c).encode.length+16 ≤ N^14 at hl
  have hx := First.relocate_run 0 (30+(deg+4)) _ _ _ _
    (P.run _ R ρ c h₂) _ (State.set_here ..) (space w h hf hu) (by omega)
  rw [State.set_set] at hx
  have hx' := hx.mono (prep_fee P B (by omega) h₀)
  have hy := B.run d hd w h hf f hv p c hn hp (Least.decrease ρ R.gens h₂)
    ht hc hs _ (hr.set (.inl rfl) _) (State.set_here ..)
  rw [State.set_set] at hy
  have hy' := hy.mono (stage_fee P B hD h₀)
  have hz := mark_run P B w h hf σ (D.run f) (p.parent_count.trans hn)
    (p.advance_compact R c (w.firstTable h hf) _ hn hp (M d hd) f) hN _
    (hr.set (.inl rfl) _) (State.set_here ..)
  rw [State.set_set] at hz
  have total := LocalRun.after h₁ (LocalRun.after hx' (hy'.before hz))
  refine total.mono ?_
  exact Nat.le_sub_one_of_lt (by rw [Nat.lt_iff_add_one_le,Nat.add_comm]; exact step_fee P B h₀)

end GI.Graph.FirstPlans.Frame.Layers
