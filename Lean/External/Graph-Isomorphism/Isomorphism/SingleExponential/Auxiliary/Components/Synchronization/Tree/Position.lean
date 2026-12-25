module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.State
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Budget

@[expose] public section

/-!
# A position in the upward scan of the covering tree
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate

section

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Finite G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : Demand q.P q.R q.x.val q.y.val d)
    (hs : 1 ≤ Fintype.card X)

abbrev scanNode (r : ℕ) :=
  treeState A q.gens q.top q.u q.faithful largeLevelC (by decide) r

abbrev scanDepth : Fin A.n :=
  treeDepth A q.gens q.top q.u q.faithful largeLevelC (by decide) hs

/-- At the lowest level the child list consists of leaf occurrences.
Higher up it consists of the parents from the previous step. -/
structure Position where
  r : ℕ
  hr : r ≤ (scanDepth q A hs).val
  E : Deck G
  unit : UnitBase E
  smaller : E.J ≤ (scanNode q A r).deck.J
  size : E.size ≤ A.n ^ 2
  width : E.J.relIndex (scanNode q A r).H ≤
    max 1 (Fintype.card X ^ 2) * levelThreshold A (Fintype.card X) largeLevelC r
  bottom : r = (scanDepth q A hs).val → E = (scanNode q A r).leafDeck
  above : r < (scanDepth q A hs).val → E = (scanNode q A (r + 1)).deck

namespace Position

def start : Position q A hs where
  r := (scanDepth q A hs).val
  hr := le_rfl
  E := (scanNode q A (scanDepth q A hs).val).leafDeck
  unit := NodeState.leafDeck_unitBase _
  smaller := NodeState.K_le_H _
  size := (NodeState.leafDeck_size _).le.trans (NodeState.K_index_le_sq _)
  width := (treeDepth_t_le A q.gens q.top q.u q.faithful largeLevelC (by decide) hs).trans
    (Nat.le_mul_of_pos_left _ (le_max_left 1 _))
  bottom _ := rfl
  above h := False.elim (Nat.lt_irrefl _ h)

variable {q A hs} (pos : Position q A hs)

/-- The parent deck becomes the child deck of the next scan. -/
def next (h : 0 < pos.r) : Position q A hs where
  r := pos.r - 1
  hr := (Nat.sub_le _ _).trans pos.hr
  E := (scanNode q A pos.r).deck
  unit := NodeState.deck_unitBase _
  smaller := treeState_H_antitone A q.gens q.top q.u q.faithful largeLevelC (by decide)
    (Nat.sub_le pos.r 1)
  size := (NodeState.deck_size _).le.trans (NodeState.H_index_le_sq _)
  width := by
    have lt := lt_of_lt_of_le (Nat.sub_lt h (by decide : 0 < 1)) pos.hr
    have w := (treeState_branch_bounds A q.gens q.top q.u q.faithful largeLevelC
      (by decide) hs lt).2
    rw [Nat.sub_add_cancel h] at w
    exact w
  bottom eq := False.elim ((lt_of_lt_of_le (Nat.sub_lt h (by decide : 0 < 1)) pos.hr).ne eq)
  above _ := by rw [Nat.sub_add_cancel h]

end Position
end

namespace Position

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    {hs : ∀ i, 1 ≤ Fintype.card (X i)}

/-- The level alone determines both lists in the child deck. -/
theorem display (pos : ∀ i, Position (q i) (A i) (hs i)) (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) (hr : Num Γ (fun i => (pos i).r)) :
    CoverRAM.Display Γ (fun i => (q i).u) (fun i => (pos i).E) := by
  have depth := treeDepthNum h hb hs largeLevelC (by decide)
  have first := treeLeafDeckDisplay h hb largeLevelC (by decide) (fun i => (pos i).r) hr
  have later := treeDeckDisplay h hb largeLevelC (by decide) (fun i => (pos i).r + 1)
    (hr.add (Num.const _ 1))
  have read (f : ∀ i, Deck (G i) → List (G i))
      (left : PermList Γ (fun i => (f i (scanNode (q i) (A i) (pos i).r).leafDeck).map (q i).u))
      (right : PermList Γ (fun i =>
        (f i (scanNode (q i) (A i) ((pos i).r + 1)).deck).map (q i).u)) :
      PermList Γ (fun i => (f i (pos i).E).map (q i).u) := by
    apply (Word.iteEq hr depth left right).congr
    intro i
    dsimp only
    split
    · rename_i he
      rw [(pos i).bottom he]
    rename_i ne
    rw [(pos i).above (lt_of_le_of_ne (pos i).hr ne)]
  exact ⟨first.faithful, first.degree,
    read (fun _ => Deck.gens) first.generators later.generators,
    read (fun _ => Deck.reps) first.representatives later.representatives⟩

end Position

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
