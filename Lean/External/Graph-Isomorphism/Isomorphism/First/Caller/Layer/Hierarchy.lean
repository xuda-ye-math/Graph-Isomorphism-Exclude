module

public import Isomorphism.First.Caller.Layer.Terminal

@[expose] public section

/-!
# Iterating along the exact hierarchy chosen by the reduction

The induction follows the decreasing row count. Each completed stage
supplies the matrix invariant for the next iteration. The execution
log is the concatenation of the two adaptive logs with the upper
dialogue evaluated on the actual lower answer.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Level GI.RAM.First.Sweep GI.Tables

variable {deg k a d n N : ℕ} {r : Rates} {M : Orbits.Services r a}
    (P : Prepare) (B : Stage deg k M)
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (hm : (M d hd).Correct)
    (hN : (Orbits.bits w h hf).length+16 ≤ N)
    (s : State) (hr : Orbits.Ready w h hf deg s)

theorem step_bound {n m x : ℕ} (hm : m < n) (hx : 0 < x) :
    1+(x-1)+x*m ≤ x*n := by
  have hy := Nat.mul_le_mul_left x hm
  rw [Nat.mul_succ] at hy
  omega

include hv hm hN hr in
theorem walk_run (ρ : RightAction w.baseGroup (Fin n)) (hn : n ≤ (w.firstTable h hf).rows)
    (h₁ : 1 ≤ n) (ht : ρ.Transitive) (c : Cells w.baseGroup n)
    (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c) :
    let R := w.firstBase h hf
    let H := Hierarchy.build R.gens R.generated ρ h₁ ht
    let D := H.run R (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) (M d hd) hn c
    cost w h hf f D ≤ N →
    LocalRun (Resolve.rawPort k w h hf f) (walk deg (prep P deg) B.code)
      (s.set 0 (marked (packet R ρ c)))
      (s.set 0 (Orbits.wire w h hf (shrink R (D.run f)))) (D.requests f)
      (levelWork P B N * n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      dsimp only
      rw [Hierarchy.build,Hierarchy.run,Nat.mul_one]
      intro _
      exact terminal_run P B w h hf f ρ c hn hs hN s hr
    | n+2 =>
      let R := w.firstBase h hf
      let t := w.firstTable h hf
      let h₂ : 2 ≤ n+2 := by omega
      let p := Least.layer ρ R.gens R.generated h₂
      let σ := Least.action ρ R.gens R.generated h₂
      let hp := Least.primitive ρ R.gens R.generated h₂ ht
      let hm' := Least.decrease ρ R.gens h₂
      let h₁' := Least.positive ρ R.gens h₂
      let ht' := Least.transitive ρ R.gens R.generated h₂ ht
      let h₀ := (by decide : 1 ≤ 5).trans hd
      let hy := p.parent_count.trans hn
      let D := p.advance R c t h₀ hn hp (M d hd)
      let H := Hierarchy.build R.gens R.generated σ h₁' ht'
      let K := H.run R t h₀ (M d hd) hy
      dsimp only
      rw [Hierarchy.build,Hierarchy.run]
      change cost w h hf f (D.bind K) ≤ N → LocalRun _ _ _
        (s.set 0 (Orbits.wire w h hf (shrink R ((D.bind K).run f))))
        ((D.bind K).requests f) _
      intro hB
      have he := p.advance_exact R c t h₀ hn hp (M d hd) f hm hc hs (fun q _ => hv q)
      have hs' := p.advance_compact R c t h₀ hn hp (M d hd) f
      have hc' : Compatible σ (entries (D.run f)) := he.symm ▸ p.compatible hc
      have hy₁ := step_run P B hd w h hf f hv ρ c hn hs hN h₂ ht hc s hr
        ((children f D K).1.trans hB)
      have hy₂ := ih _ hm' σ hy h₁' ht' (D.run f) hc' hs' ((children f D K).2.trans hB)
      have htop : (Test.top 0).eval (s.set 0 (marked (packet R ρ c))) = true := by
        simp [Test.eval,marked,packet]
      rw [Query.run_bind,Query.requests_bind]
      refine (First.Level.next htop hy₁ hy₂).mono (step_bound hm' ?_)
      have hx := initial_fee P B (show 0 < N by omega)
      omega

end GI.Graph.FirstPlans.Frame.Layers
