module

public import Isomorphism.First.Quartic.LabelCells.Meet
public import GIMachine.First.Listed.Pop

@[expose] public section

/-!
# The reverse-order fold in the ambient group

One step consumes the top packed operand and intersects it with the
answer to the remaining constraints. The accumulator is compact after
every step. Distinct occurrences in the trace remain distinct.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables GI.RAM.Formula

variable (B : Base) {deg k : ℕ} (E : First.Meet.Engine deg)

def test (deg : ℕ) := Test.nonempty (31+deg)
noncomputable def step := Block.seq (.basic (pop deg)) E.code
noncomputable def unitCost (n : ℕ) := 1 + (1 + (26*n^7+11) + E.price n)

theorem unitCost_poly : Poly (unitCost E) :=
  (Poly.const 1).add (((Poly.const 1).add (((Poly.const 26).mul
    (First.Stage.power Poly.input 7)).add (Poly.const 11))).add E.price_poly)

def fold (l : List (Answer B.G)) := Tables.Listed.conjunction B.R B.r B.t B.hd l

variable (hk : deg+5 ≤ k) (s : State) (hs : Ready B deg s) (h₀ : s.reg 0 = [])
    {n : ℕ} (hn : B.N ≤ n) (ht : (table B).length ≤ n)

include hs h₀ hk hn ht

theorem one (x z : Answer B.G) (hx : Compact B.p x) (hz : Compact B.p z)
    (tail : Bits) :
    let q := Pair.meet B.R B.hd B.r B.t x z
    Segment (port k B.W B.f) (test deg) (step E)
      (active deg s (Driver.frame (B.showAnswer x) ++ tail) (B.showAnswer z))
      (active deg s tail (B.showAnswer (q.run B.f))) (q.requests B.f) (unitCost E n) := by
  intro q
  let u := s.set (31+deg) tail
  have hu : Ready B deg u := by
    refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
    · rw [show u = _ from rfl,State.set_other _ (show i ≠ 31+deg by omega)]
      exact hs.1.1 i hi
    · change u.reg 26 = _
      unfold u
      rw [State.set_other _ (by omega)]
      exact hs.1.2
    · unfold u
      rw [State.set_other _ (show 30+deg ≠ 31+deg by omega)]
      exact hs.2
  have hzero : u.reg 0 = [] := by
    unfold u
    rw [State.set_other _ (by omega)]
    exact h₀
  have hp := pop_run deg s (hs.1.1 1 (.inl (by decide))) (hs.1.1 2 (.inl (by decide)))
    (B.showAnswer x) tail (B.showAnswer z)
  have hm := meet B E hk u hu hzero ((Nat.le_succ _).trans (B.degree.trans hn)) ht x z hx hz
  have hr := LocalRun.after hp hm
  have hl : (B.showAnswer x).length ≤ n^7 :=
    Primitive.display_length B.W x hx (B.degree.trans hn) (B.two.trans hn)
  apply Segment.mono (Segment.step (v := test deg) ?_ hr)
  · unfold unitCost
    omega
  · simp (disch := omega) only [test,Test.eval,active,State.set_other,State.set_here,frame_test]
    rfl

theorem segment (l : List (Answer B.G)) (hl : ∀ x ∈ l, Compact B.p x) (tail : Bits) :
    let q := fold B l
    Segment (port k B.W B.f) (test deg) (step E)
      (active deg s (bundle B.W l ++ tail) (B.showAnswer (Orbit.start B.R)))
      (active deg s tail (B.showAnswer (q.run B.f))) (q.requests B.f) (unitCost E n * l.length) := by
  induction l generalizing tail with
  | nil =>
    rw [List.length_nil,Nat.mul_zero]
    exact Segment.nil
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hl
    dsimp only [fold]
    rw [bundle_cons,List.append_assoc,Tables.Listed.conjunction,Query.requests_bind,
      Query.run_bind,List.length_cons,Nat.mul_succ]
    intro t log m cont
    exact Segment.append
      (ih hl.2 (Driver.frame (B.showAnswer x) ++ tail))
      (one B E hk s hs h₀ hn ht x ((fold B xs).run B.f) hl.1
        (Tables.Listed.conjunction_compact _ _ _ _ _ _) tail) cont

theorem loop (l : List (Answer B.G)) (hl : ∀ x ∈ l, Compact B.p x) :
    let q := fold B l
    LocalRun (port k B.W B.f) (.loop (test deg) (step E))
      (active deg s (bundle B.W l) (B.showAnswer (Orbit.start B.R)))
      (active deg s [] (B.showAnswer (q.run B.f))) (q.requests B.f)
      (unitCost E n * l.length + 1) := by
  dsimp only
  rw [← List.append_nil (bundle B.W l)]
  exact Segment.finish (segment B E hk s hs h₀ hn ht l hl [])
    (by simp (disch := omega) [active,test,Test.eval])

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
