module

public import GIMachine.Graph.Controller.Tabulate
public import GIReduce.Graph.Controller.Measure
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Counting successful tests using unary words

Nested loops can accumulate a sum directly in the destination register.
No stack address is computed by a unit-cost arithmetic operation.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n key dst count scratch fee : ℕ} {s : State} {p : Program} {g : Gate}

theorem flatten_ones (xs : List ℕ) :
    (xs.map ones).flatten = ones xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.sum_cons,ones_add]

theorem sum_run (f : Fin n → ℕ) (h : Writes s key dst p (fun i => ones (f i)) fee)
    (hn : s.reg count = ones n) (hk : s.reg key = [])
    (hs : s.reg scratch = []) (h₁ : count ≠ key) (h₂ : count ≠ scratch)
    (h₃ : key ≠ scratch) (h₄ : key ≠ dst) :
    RunsTo (tabulate count key scratch p) s
      (s.set dst (ones (∑ i, f i) ++ s.reg dst)) (tableFee n fee) := by
  have tab := tabulate_run h hn hk hs h₁ h₂ h₃ h₄
  have e : (List.ofFn fun i => ones (f i)).flatten = ones (∑ i, f i) := by
    change (List.ofFn (ones ∘ f)).flatten = _
    rw [← List.map_ofFn,flatten_ones,Fin.sum_ofFn]
  rw [e] at tab
  exact tab

def increment (dst : ℕ) (g : Gate) := g (.op (.push dst true)) .skip

def countTrue (count key scratch dst : ℕ) (g : Gate) :=
  tabulate count key scratch (increment dst g)

theorem countTrue_run (f : Fin n → Bool)
    (test : ∀ (i : Fin n) (tail : Bits),
      Holds g ((s.set dst tail).set key (ones (i.val+1))) (f i) fee)
    (hn : s.reg count = ones n) (hk : s.reg key = [])
    (hs : s.reg scratch = []) (h₁ : count ≠ key) (h₂ : count ≠ scratch)
    (h₃ : key ≠ scratch) (h₄ : key ≠ dst) :
    RunsTo (countTrue count key scratch dst g) s
      (s.set dst (ones (tally f) ++ s.reg dst)) (tableFee n (fee+1)) := by
  unfold countTrue tally
  apply sum_run _ _ hn hk hs h₁ h₂ h₃ h₄
  intro i tail
  apply test i tail
  dsimp only
  cases f i with
  | true =>
    have step := Executes.op ((s.set dst tail).set key (ones (i.val+1))) (.push dst true)
    simp only [Op.apply, Op.cost, State.set_other _ h₄.symm, State.set_here,
      State.swap_set _ h₄, State.set_set] at step
    exact step.within
  | false => exact (Executes.skip _).within

end GI.RAM.GraphControl
