module

public import Isomorphism.First.Caller.Wreath.Compatibility

@[expose] public section

/-!
# A concrete matched-grid short request
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Send

open GI.RAM GI.Tables GI.RAM.First.Blocks

variable {deg k d : ℕ} {x : State}

theorem space (hs : (localPort (deg+12)).prepared d x) :
    Window.vacant (deg+17) (x.set 0 []) := by
  intro i hi
  by_cases h : i = 0
  · subst i
    rfl
  rw [State.set_other _ h]
  exact hs.1 i (by omega)

theorem slot (hs : (localPort (deg+12)).prepared d x) (v : Bits) :
    (localPort (deg+12)).prepared d (x.set 0 v) := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i hi
  · change (x.set 0 v).reg 26 = _
    rw [State.set_other _ (show 26 ≠ 0 by decide)]
    exact hs.2

variable {r : Rates} {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}

theorem execute (E : Engine deg) (hk : deg+13 ≤ k) (f : w.FirstReplies h hf r)
    (valid : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)
    (hc : ∀ i j, Compact w.p ((p.grid a c u).cell i j))
    (hs : (localPort (deg+12)).prepared d x) (hw : x.reg 0 = alignedWord w h hf p a c u z) :
    let D := p.send (w.firstBase h hf) a c u r (w.firstTable h hf) hd z
    ∃ b, Block.Eval (Resolve.rawPort k w h hf f) E.code x
      (x.set 0 (Orbits.wire w h hf (D.run f))) b (D.requests f) ∧
      b ≤ E.price (Orbits.cost w h hf f D) := by
  intro D
  let task := job w h hf p a c u hd z r
  have call := invoke w h hf p a c u hd z hk (slot hs []) f
  have bound := fits w h hf p a c u hd z f hc
  have free : (x.set 0 []).reg 28 = [] := (slot hs []).1 28 (.inl (by decide))
  have run := E.execute (w.firstBase h hf) (p.positive a) bound (space hs) free
    (port := Resolve.rawPort k w h hf f) (job := task) (z := f task) (valid task).2 call
  unfold alignedWord at hw
  rw [State.set_set,State.set_set,x.set_eq hw] at run
  have out : D.run f = shrink (w.firstBase h hf) ((f task).map (First.Blocks.read (p.positive a))) :=
    read_eq (w.firstBase h hf) p a c u hd z (f task)
  rw [out]
  exact run

noncomputable def build (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) : Layers.Send deg k r := by
  let E := engine deg
  let price := E.price_bound.choose_spec.choose_spec
  refine ⟨E.code,E.price_bound.choose,E.price_bound.choose_spec.choose,?_⟩
  intro d w h hf f valid n m ρ σ p a c u hd z hc D x hs hw
  obtain ⟨b,run,bound⟩ := execute E hk f valid p a c u hd z hc hs hw
  exact ⟨b,run,bound.trans (price _ (by unfold Orbits.cost; omega))⟩

theorem build_code (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) :
    (build deg k r hk).code = (engine deg).code := rfl

theorem available (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) : Nonempty (Layers.Send deg k r) :=
  ⟨build deg k r hk⟩

end GI.Graph.FirstPlans.Frame.Layers.Send
