module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Contract
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Direct
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.BridgeDerived

@[expose] public section

/-!
# The local input to a field-fixing branch
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

/-- The translated target on a subgroup fixing the source parent. -/
abbrev branchSet {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {q : Comparison p G X W} {d : Hand} {A : q.DemandAt d}
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)
    (i : B.F.deck.Index) (N : Subgroup G) (τ : G) : Set N :=
  {g | ∃ v, B.F.level.nodeTarget B.v.result.rules i (g.val * τ) v}

/-- A comparison on one field-fixing branch of a parent pair. -/
abbrev BranchProgram :=
  ∀ {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)
    (i j : B.F.deck.Index) (N : Subgroup G) (l : List N) (τ : G),
    N ≤ B.F.deck.action.stabilizer i →
    N ≤ fieldStab (vertex q.P q.R d).motion (Tree.deckCenter A B.F.deck i) →
    listGroup l = ⊤ → B.F.deck.action.act i τ = j →
    Request q N l (branchSet (q := q) B i N τ) A.size

/-- The branch renderer is called with the same order of labels used by the frame. -/
def BranchProgram.Renders (k : BranchProgram) : Prop :=
  ∀ {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) {d : Hand}
    (A : ∀ i, (q i).DemandAt d)
    (B : ∀ i, Tree.ThinFailure (A i) (q i).gens (Fintype.card (X i)) largeLevelC)
    (j t : ∀ i, (B i).F.deck.Index) (N : ∀ i, Subgroup (G i)) (l : ∀ i, List (N i))
    (τ : ∀ i, G i) (h : ∀ i, N i ≤ (B i).F.deck.action.stabilizer (j i))
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion
      (Tree.deckCenter (A i) (B i).F.deck (j i)))
    (hl : ∀ i, listGroup (l i) = ⊤) (hm : ∀ i, (B i).F.deck.action.act (j i) (τ i) = t i),
    Visible Γ q d (fun i => (B i).F.child) (fun i => (B i).v) →
    CoverRAM.Display Γ (fun i => (q i).u) (fun i => (B i).F.deck) →
    Synchronization.Tree.ProjMap Γ (fun i => (B i).F.proj) →
    Num Γ (fun i => Fintype.card (X i)) → Num Γ (fun i => 2 ^ Fintype.card (X i)) →
    Num Γ (fun i => (j i).val) → Num Γ (fun i => (t i).val) →
    PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype)) →
    Scan.Table Γ (fun i => (q i).u (τ i)) →
    Double.Read Γ (fun i =>
      (k (q i) (A i) (B i) (j i) (t i) (N i) (l i) (τ i) (h i) (fix i) (hl i) (hm i)).job)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
