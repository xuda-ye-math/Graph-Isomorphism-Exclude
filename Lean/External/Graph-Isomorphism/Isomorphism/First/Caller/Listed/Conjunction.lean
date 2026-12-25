module

public import Isomorphism.First.Caller.Listed.Step

@[expose] public section

/-!
# A right fold of all selected cell constraints

The inner stack is in reverse order. The induction traverses the
suffix first and finishes with its head, matching the bind order of
the logical query tree exactly. Extra records after this segment
are left untouched until the next segment starts.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates} (B : Orbits.Meet deg k r)
    (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (s : State) (hs : Orbits.Ready w h hf deg s)

def loop := Block.loop (test deg) (step B)

include hv hs in
theorem segment_run (zs : List (Tables.Answer w.baseGroup)) (hc : ∀ z ∈ zs, Compact w.p z)
    (tail : Bits) {N : ℕ}
    (hn : Orbits.cost w h hf f (Tables.Listed.conjunction (w.firstBase h hf)
      r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) zs) ≤ N) :
    let R := w.firstBase h hf
    let D := Tables.Listed.conjunction R r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) zs
    Segment (Resolve.rawPort k w h hf f) (test deg) (step B)
      (active deg s (bundle R zs ++ tail) (Orbits.wire w h hf (Orbit.start R)))
      (active deg s tail (Orbits.wire w h hf (D.run f))) (D.requests f) (unitCost B N * zs.length) := by
  induction zs generalizing tail with
  | nil =>
    dsimp only
    rw [List.length_nil,Nat.mul_zero]
    intro t log m cont
    exact Segment.nil cont
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    let R := w.firstBase h hf
    let T := w.firstTable h hf
    let P := Tables.Listed.conjunction R r T ((by decide : 1 ≤ 5).trans hd) xs
    let K := Pair.meet R ((by decide : 1 ≤ 5).trans hd) r T x
    change Orbits.cost w h hf f (P.bind K) ≤ N at hn
    obtain ⟨hP,hK⟩ := Orbits.children f P K
    dsimp only
    rw [bundle_cons,List.append_assoc,Tables.Listed.conjunction,Query.requests_bind,
      Query.run_bind,List.length_cons,Nat.mul_succ]
    intro t log m cont
    exact Segment.append
      (ih hc.2 (Driver.frame (Orbits.wire w h hf x) ++ tail) (hP.trans hn))
      (one B hd w h hf f hv x (P.run f) hc.1
        (Tables.Listed.conjunction_compact R r T _ f xs) s hs tail (hK.trans hn)) cont

include hv hs in
theorem loop_run (zs : List (Tables.Answer w.baseGroup)) (hc : ∀ z ∈ zs, Compact w.p z)
    {N : ℕ} (hn : Orbits.cost w h hf f (Tables.Listed.conjunction (w.firstBase h hf)
      r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) zs) ≤ N) :
    let R := w.firstBase h hf
    let D := Tables.Listed.conjunction R r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) zs
    LocalRun (Resolve.rawPort k w h hf f) (loop B)
      (active deg s (bundle R zs) (Orbits.wire w h hf (Orbit.start R)))
      (active deg s [] (Orbits.wire w h hf (D.run f))) (D.requests f) (unitCost B N * zs.length+1) := by
  dsimp only
  rw [← List.append_nil (bundle (w.firstBase h hf) zs)]
  exact Segment.finish (segment_run B hd w h hf f hv s hs zs hc [] hn) (by simp (disch := omega) [active,test,Test.eval])

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
