module

public import Isomorphism.First.Caller.Orbit.Restriction
public import Isomorphism.First.Caller.Preamble

@[expose] public section

/-!
# A reusable transitive-subtable operation

The hierarchy block receives the compressed, numbered orbit packet.
It returns a short coset on the original action and preserves the
original packet for subsequent intersections. The query trace is
exactly that of the hierarchy on this orbit.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.Tables

abbrev Services (r : Rates) (a : ℕ) := ∀ d, 5 ≤ d → PrimitiveService r d a

variable {deg k d a : ℕ} {r : Rates}

def subproblem (M : Services r a) (hd : 5 ≤ d) (w : Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) (i : Fin (w.firstTable h hf).rows) :=
  (M d hd).orbitCalls ((by decide : 1 ≤ 5).trans hd) (w.firstBase h hf) (w.firstTable h hf) i

abbrev Format := ∀ {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst),
  Fin (w.firstTable h hf).rows → Bits

structure Solver (deg k : ℕ) (M : Services r a) (form : Format) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (f : w.FirstReplies h hf r), (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ i : Fin (w.firstTable h hf).rows,
      let D := subproblem M hd w h hf i
      ∀ s, Ready w h hf deg s → s.reg 0 = form w h hf i →
        ∃ n, Block.Eval (Resolve.rawPort k w h hf f) code s
          (s.set 0 (wire w h hf (shrink (w.firstBase h hf) (D.run f)))) n (D.requests f) ∧
          n ≤ A * (cost w h hf f D)^b

abbrev Resolver (deg k : ℕ) (M : Services r a) := Solver deg k M (@query)
abbrev Levels (deg k : ℕ) (M : Services r a) :=
  Solver deg k M (fun w h hf i => (compressed w h hf i).encode)

theorem Ready.set {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {s : State} (hr : Ready w h hf deg s) {i : ℕ}
    (hi : i = 0 ∨ (31+deg ≤ i ∧ i ≤ 33+deg)) (v : Bits) :
    Ready w h hf deg (s.set i v) := by
  refine ⟨⟨fun j hj => ?_,?_⟩,?_⟩
  · rw [State.set_other _ (show j ≠ i by omega)]
    exact hr.1.1 j hj
  · change (s.set i v).reg 26 = _
    rw [State.set_other _ (show 26 ≠ i by omega)]
    exact hr.1.2
  · rw [State.set_other _ (show 30+deg ≠ i by omega)]
    exact hr.2

theorem base_le {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    (f : w.FirstReplies h hf r) (D : One.Dialogue r (w.firstBase h hf) (w.firstTable h hf)) :
    (bits w h hf).length + 2 + d ≤ cost w h hf f D := by unfold cost; omega

def resolve {M : Services r a} (B : Restriction) (L : Levels deg k M) : Resolver deg k M where
  code := .seq (.basic (First.relocate 0 (30+(deg+4)) (B.program (30+(deg+4)+30)))) L.code
  A := 1+B.A (30+(deg+4)+30)+L.A
  b := max B.b L.b
  run := by
    intro d hd w h hf f hv i D s hs hw
    have he : ∀ j, 30+(deg+4) ≤ j → s.reg j = [] := fun j hj => hs.1.1 j (.inr hj)
    obtain ⟨b,hb,tb⟩ := First.relocate_run 0 (30+(deg+4)) _ _ _ _
      (B.run _ w h hf i) s hw he (by omega)
    obtain ⟨c,hc,tc⟩ := L.run d hd w h hf f hv i _ (hs.set (.inl rfl) _) (State.set_here ..)
    rw [State.set_set] at hc
    refine ⟨1+b+c,(Block.Eval.basic hb).seq hc,?_⟩
    have ht : cost w h hf f D = (bits w h hf).length+2+d+
        (D.localCost f + ((D.requests f).map (Resolve.volume w h hf)).sum) := by
      rw [cost,Nat.add_assoc _ (D.localCost f)]
    rw [ht] at tc ⊢
    exact combine_local tb tc

end GI.Graph.FirstPlans.Frame.Orbits
