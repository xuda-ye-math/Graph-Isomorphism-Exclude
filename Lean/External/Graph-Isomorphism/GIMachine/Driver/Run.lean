module

public import GIMachine.Driver.Intervals
public import GIMachine.Driver.Tree

@[expose] public section

/-!
# Correctness and cost of the recursive stack program

The local condition ranges over arbitrary valid answers to the requests
of one node. It asks for one bound on the sum of the intervals at that
node, including all dispatch ticks. The proof below supplies the actual
recursive answers and accounts separately for every child execution.
-/

namespace GI.RAM.Driver

universe u v

variable {Q : Type u} {L : Faithful.Layout Q} {Reply : Q → Type v}
    (R : Registers) (B : Code) (ready : State → Prop) (wire : Wire Reply)
    (valid : ∀ x, Reply x → Prop) (D : Faithful.Driver L Reply) (A k : ℕ)

def Local : Prop :=
  ∀ (x : Q) (f : ∀ y : L.Child x, Reply y.val), (∀ y, valid y.val (f y)) →
    ∃ n, Intervals R B ready wire x f (D.step x) (.start (wire.request x)) n ∧
      n ≤ A * (L.degree x + 2 + L.sc.d + (D.step x).localCost f)^k

variable {R B ready wire valid D A k}

/-- The upper bound N is kept constant down the recursion. The number
of nodes counts occurrences in the exact adaptive execution tree. -/
theorem Local.subtree (loc : Local R B ready wire valid D A k)
    (correct : ∀ x, valid x (D.solve x).answer)
    (s : State) (hs : ready s) (hm : s.reg R.mode = []) (N : ℕ)
    (x : Q) (bound : L.degree x + 2 + L.sc.d + (D.solve x).tree.cost ≤ N) (tail : Bits) :
    Segment R B (R.start s (wire.request x) tail)
      (R.returned s (wire.response x (D.solve x).answer) tail)
      (A * N^k * (D.solve x).tree.nodes) := by
  induction h : L.degree x using Nat.strong_induction_on generalizing x tail with
  | ind m ih =>
    obtain ⟨n,parts,hn⟩ := loc x (D.service x) (fun y => correct y.val)
    have hw := D.node_local_le x
    have hl : n ≤ A * N^k := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    let price (y : L.Child x) := A * N^k * (D.solve y.val).tree.nodes
    have hb : ∀ y ∈ (D.step x).requests (D.service x), ∀ suffix,
        Segment R B (R.start s (wire.request y.val) suffix)
          (R.returned s (wire.response y.val (D.service x y)) suffix) (price y) := by
      intro y hy suffix
      have hd := L.child_lt y
      have hc := D.child_cost_le x y hy
      exact ih (L.degree y.val) (by omega) y.val (by omega) suffix rfl
    have he := parts.graft s hs hm tail price hb
    rw [D.answer_eq x, ← D.charge_nodes x]
    exact he.mono (Nat.add_le_add_right hl _)

/-- This version keeps the exact node count and the fixed wrapper cost. -/
theorem Local.run_nodes (loc : Local R B ready wire valid D A k)
    (correct : ∀ x, valid x (D.solve x).answer)
    (x : Q) (s : State) (hs : ready s) (hm : s.reg R.mode = [])
    (hi : s.reg R.slot = wire.request x) :
    RunsTo (program R B) s (s.set R.slot (wire.response x (D.solve x).answer))
      (A * (L.degree x + 2 + L.sc.d + (D.solve x).tree.cost)^k *
        (D.solve x).tree.nodes + 11) :=
  wrap R B s _ _ hm hi (loc.subtree correct s hs hm _ x le_rfl _)

/-- The branch exponents turn the node count into a fixed polynomial
overhead in the root degree, parameter, and charged work. -/
theorem Local.run (loc : Local R B ready wire valid D A k)
    (correct : ∀ x, valid x (D.solve x).answer) {a b : ℕ}
    (x : Q) (branches : (D.solve x).tree.Branches L.sc.P a b)
    (s : State) (hs : ready s) (hm : s.reg R.mode = [])
    (hi : s.reg R.slot = wire.request x) :
    RunsTo (program R B) s (s.set R.slot (wire.response x (D.solve x).answer))
      ((A+11) * (L.degree x + 2 + L.sc.d + (D.solve x).tree.cost)^(k+1+8*(a+b))) := by
  apply (loc.run_nodes correct x s hs hm hi).mono
  let N := L.degree x + 2 + L.sc.d + (D.solve x).tree.cost
  have hn : (D.solve x).tree.nodes ≤ N ^ (1 + 8*(a+b)) :=
    (D.branching_nodes x branches).trans (Nat.pow_le_pow_left (by unfold N; omega) _)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.add_assoc k,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hn
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

end GI.RAM.Driver
