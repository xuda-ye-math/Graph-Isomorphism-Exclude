module

public import GIMachine.Auxiliary.SingleExponential.Components.Schedule
public import Isomorphism.SingleExponential.Auxiliary.Components.Table

@[expose] public section

/-!
# Fixed and translated comparison families

A singleton gives a strict descent on the current label group.
For a larger table every cell is a translated stabilizer problem.
The caller proves compatibility and necessity of the assembled
answer. The interpreter supplies the exact cell answers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

variable {p m c : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]

structure FixedCase (q : Comparison p G X W) (m : ℕ) where
  B : Plane p G
  keep : q.goal ⊆ B.goal
  proper : B.goal ≠ Set.univ
  smaller : B.dimension < m

structure Board (q : Comparison p G X W) where
  n : ℕ
  action : RightAction G (Fin n)
  T : Table G (Fin n)
  valid : Compatible action T
  keep : q.goal ⊆ Matches action T
  proper : Matches action T ≠ Set.univ
  datum : Fin n → Fin n → Request p G
  offset : Fin n → Fin n → G
  exact : ∀ i j, (fun g : (datum i j).K => g.val * offset i j) '' (datum i j).B.goal = T i j

namespace Board

variable {q : Comparison p G X W} (b : Board q)

abbrev Index := Fin b.n

structure Price (m : ℕ) : Prop where
  ht : 2 ≤ b.n
  small : ∀ i j, b.n * (b.datum i j).B.dimension ^ 2 ≤ m ^ 2
  room : ∀ i j, (b.datum i j).B.ambient.1 ≤ m ^ 12

abbrev position (k : Fin (b.n * b.n)) := @finProdFinEquiv b.n b.n |>.symm k

def schedule (h : b.Price m) (hc : 2 ≤ c) : Schedule p G m c where
  n := b.n * b.n
  t := b.n
  ht := h.ht
  count := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by have := h.ht; omega) hc
  request k := b.datum (b.position k).1 (b.position k).2
  small _ := h.small _ _
  room _ := h.room _ _

end Board

end GI.RAM.Auxiliary.SingleExponential.Components
