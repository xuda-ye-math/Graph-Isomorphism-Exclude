module

public import Isomorphism.First.Caller.Stage.Encoding

@[expose] public section

/-!
# Instantiating the cell interface in the matrix traversal

The outer orbit packet and the degree are immutable throughout the
matrix build. Every individual cell is charged against the full
dialogue at exactly the same reply function.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Traversal

open GI.RAM GI.RAM.First.Stage GI.Tables

variable {d deg k a n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) {ρ : RightAction w.baseGroup (Fin n)}
    {σ : RightAction w.baseGroup (Fin m)} (p : Layer ρ σ) (c : Cells w.baseGroup n)
    (hn : n ≤ (w.firstTable h hf).rows) (hp : ∀ i, (p.children i).action.Primitive)

def ready (deg : ℕ) (s : State) :=
  (localPort (deg+12)).prepared d s ∧ s.reg (30+deg) = Orbits.bits w h hf

theorem initial {s : State} (hs : Orbits.Ready w h hf deg s) : ready w h hf deg s := by
  refine ⟨⟨fun j hj => hs.1.1 j ?_,hs.1.2⟩,hs.2⟩
  omega

theorem preserve {s : State} {j : ℕ} (hs : ready w h hf deg s)
    (hj : j = 0 ∨ 34+deg ≤ j ∧ j ≤ 41+deg) (u : Bits) :
    ready w h hf deg (s.set j u) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · rw [State.set_other _ (show i ≠ j by omega)]
    exact hs.1.1 i hi
  · change (s.set j u).reg 26 = _
    rw [State.set_other _ (show 26 ≠ j by omega)]
    exact hs.1.2
  · rw [State.set_other _ (show 30+deg ≠ j by omega)]
    exact hs.2

theorem solver (C : Cell deg k M)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (hm : m < n) (ht : ρ.Transitive) (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c) :
    let D := allPairs hd w h hf p c hn hp M
    let N := cost w h hf f D
    Solves deg (Resolve.rawPort k w h hf f) C.code (ready w h hf deg)
      (context (w.firstBase h hf) p c) (fun i j => Orbits.wire w h hf (D.run f i j))
      (fun i j => (visit hd w h hf p c hn hp M (i,j)).requests f) (C.A*N^C.b) (N^7) := by
  let D := allPairs hd w h hf p c hn hp M
  have size : (Orbits.bits w h hf).length+2 ≤ cost w h hf f D := by unfold cost; omega
  refine ⟨fun hs hj u => preserve w h hf hs hj u, ?_, ?_⟩
  · intro i j s hr h₀
    have step := C.run d hd w h hf f hv p c hn hp hm ht hc hs i j s hr.1 hr.2 h₀
    have he : D.run f i j = (visit hd w h hf p c hn hp M (i,j)).run f :=
      Layer.advance_apply _ _ _ _ _ _ _ _ _ _ _
    change First.Sweep.LocalRun _ _ _ (s.set 0 (Orbits.wire w h hf (D.run f i j))) _ _
    rw [he]
    exact step.mono (Nat.mul_le_mul_left C.A (Nat.pow_le_pow_left
      (cost_le hd w h hf f p c hn hp M i j) _))
  · intro i j
    have valid : SmallCells w.p (D.run f) := Layer.advance_compact _ _ _ _ _ _ _ _ _
    exact Orbits.wire_size size _ (valid i j)

end GI.Graph.FirstPlans.Frame.Layers.Traversal
