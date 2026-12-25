module

public import Isomorphism.First.Caller.Listed.Trace
public import GIMachine.First.Listed.Load

@[expose] public section

/-!
# Length bounds for the pending stack and buffered answers

Stack frames include a length delimiter and the entire saved word.
Both the number of alternatives and the number of children are bounded
by the common parameter. There is no bound on the number of successes.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Listed GI.Tables

variable {I : Type} {d N : ℕ} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} (hn : (Orbits.bits w h hf).length+2 ≤ N)

def stackSize (N : ℕ) := 2*((2*N^7+1)*N)+1

include hn in
theorem trials_length (select : I → List (Tables.Answer w.baseGroup)) (l : List I)
    (hc : ∀ i ∈ l, ∀ z ∈ select i, Compact w.p z) (hm : ∀ i ∈ l, (select i).length ≤ N) :
    (trials (w.firstBase h hf) select l).length ≤ stackSize N * l.length := by
  induction l with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact le_rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at hc hm
    have h₁ := ih hc.2 hm.2
    have h₂ := (bundle_size hn (select i) hc.1).trans (Nat.mul_le_mul_left _ hm.1)
    rw [trials,List.flatMap_cons,List.length_append,Driver.frame_length,
      List.length_cons,Nat.mul_succ,add_comm (stackSize N*l.length)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) 1) h₁

include hn in
theorem outputs_length (answer : I → Tables.Answer w.baseGroup) (l : List I)
    (hc : ∀ i ∈ l, Compact w.p (answer i)) :
    (l.flatMap fun i => Orbits.wire w h hf (answer i)).length ≤ N^7*l.length := by
  induction l with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact le_rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at hc
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      add_comm (N^7*l.length)]
    exact Nat.add_le_add (Orbits.wire_size hn (answer i) hc.1) (ih hc.2)

theorem stack_bound {x m : ℕ} (hm : m ≤ N) (hx : x ≤ stackSize N * m) :
    x ≤ 7*N^9 := by
  have ht := hx.trans (Nat.mul_le_mul_left _ hm)
  have h₁ := Nat.le_self_pow (by decide : 9 ≠ 0) N
  have h₂ : N^2 ≤ N^9 := by
    by_cases h : N = 0
    · simp [h]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold stackSize at ht
  ring_nf at ht
  omega

theorem output_bound {y m : ℕ} (hm : m ≤ N) (hy : y ≤ N^7 * m) :
    y ≤ N^8 := by
  rw [show 8 = 7+1 from rfl,pow_succ]
  exact hy.trans (Nat.mul_le_mul_left _ hm)

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
