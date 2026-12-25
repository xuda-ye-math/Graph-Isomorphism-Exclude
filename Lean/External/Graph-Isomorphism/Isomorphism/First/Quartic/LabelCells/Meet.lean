module

public import Isomorphism.First.Quartic.LabelCells.Frame
public import GIMachine.First.Quartic.LabelCells.Bundle
public import Isomorphism.First.Caller.Meet.Compatibility

@[expose] public section

/-!
# One intersection in the active scope

The outer numbering can have a padded list of generators. We make the
request with the visible list and recompress the literal reply after
projecting through the one-block action. Compression on the two lists
is equal. The missing-operand case makes no query.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Sweep GI.Tables GI.RAM.First.Meet

variable (B : Base) {deg k : ℕ}

def table := ((First.Quartic.LabelCells.ambient B.W).packet B.W).encode

def job (x y : GeneratorCoset B.G) : B.Request :=
  ⟨(Pair.request B.hd x y).overBase,(Pair.request B.hd x y).allowed _ _⟩

def Ready (deg : ℕ) (s : State) : Prop :=
  (localPort (deg+4)).prepared B.d s ∧ s.reg (30+deg) = table B

theorem invocation (s : State) (hs : Ready B deg s) (hk : deg+5 ≤ k)
    (x y : GeneratorCoset B.G) :
    let q := job B x y
    port k B.W B.f q (s.set 0 (First.Meet.packet B.W x y))
      (s.set 0 (tag ((B.f q).map (GeneratorCoset.project (padded B.W))))) := by
  intro q
  refine ⟨rfl,local_ready hk ?_,?_,?_⟩
  · refine ⟨fun i hi => ?_,?_⟩
    · rw [State.set_other _ (show i ≠ 0 by omega)]
      exact hs.1.1 i hi
    · exact hs.1.2
  · exact (Orbits.Meet.raw_eq B.W B.hd x y).symm
  · rw [State.set_set]
    rfl

variable (E : Engine deg) (hk : deg+5 ≤ k)
    (s : State) (hs : Ready B deg s) (h₀ : s.reg 0 = [])

include hs h₀ in
theorem space : Window.vacant (deg+9) s := by
  intro i hi
  by_cases h : i = 0
  · exact h ▸ h₀
  exact hs.1.1 i (by omega)

include hk hs h₀ in
theorem meet {n : ℕ} (hn : B.p ≤ n) (ht : (table B).length ≤ n)
    (x y : Answer B.G) (hx : Compact B.p x) (hy : Compact B.p y) :
    let q := Pair.meet B.R B.hd B.r B.t x y
    LocalRun (port k B.W B.f) E.code
      (s.set 0 (B.showAnswer x ++ B.showAnswer y))
      (s.set 0 (B.showAnswer (q.run B.f))) (q.requests B.f) (E.price n) := by
  intro q
  have hv := space B s hs h₀
  have size := source_size B.W hx hy hn
  cases x with
  | none => exact E.empty_run hv hs.2 ht size (ask_empty _ _)
  | some x =>
    cases y with
    | none =>
      exact E.empty_run hv hs.2 ht size
        (ask_missing B.W (First.Quartic.LabelCells.ambient B.W) (x.project B.W.action))
    | some y =>
      let a := job B x y
      have h := E.meet_run B.W (First.Quartic.LabelCells.ambient B.W) hv hs.2 ht hn hx hy
        (port := port k B.W B.f) (q := a) (z := B.f a) (B.valid a).2
        (invocation B s hs hk x y)
      have out : q.run B.f = shrink B.W
          ((B.f a).map (GeneratorCoset.project (RAM.First.Meet.project B.d B.G))) :=
        (Orbits.Meet.read_eq B.R B.hd x y (B.f a)).trans (B.shrink_eq _)
      rw [out]
      exact h

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
