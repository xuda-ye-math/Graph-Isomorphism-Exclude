module

public import GIReduce.Position.Budget.Branch
public import GIReduce.Position.Budget.PureGenerators

@[expose] public section

/-!
# A vector cell from the input generators

Use actual generators for the projected complement and a pure permutation
group for the span calls. No enumeration of the whole batch is needed.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Presentation

open Tables GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (hc : A.LocalCommutes D)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (x y : V) (i j : p.Index) [Finite G] [Finite L]
  (ℓ : X → ℕ) (hℓ : ∀ u, Nat.card (A.locals (A.color u)) ≤ 2^ℓ u)

abbrev VectorCellReply :=
  (A.batchFamily η p D hc t cover).BranchReply x y (A.projection η p i) (A.pure (p.atRow i)) (p.atRow j)

def handle (q : GeneratorCoset L) :
    Query (VectorCellReply p D hc cover x y i j) (Option (GeneratorCoset L)) :=
  (A.batchFamily η p D hc t cover).vectorBranch (B' := p.atRow j)
    x y (R.corrections D e a b x) η R.recover (A.projection η p i) (p.atRow_mem i)
    A.ambient.subtype_injective (A.complement_le _) (R.listedDomain (p.atRow i))
    (A.projectedGenerators η p i R.actual R.actual_top) (A.projectedGenerators_top η p i _ _)
    e a b (R.cyclic (p.atRow i) D b x) (R.cyclic (p.atRow j) D b y)
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 q
    (A.pure (p.atRow i)) (pure_le A.action _) (R.batchTest _) (R.batchTest_spec _)
    (localTest _) (localTest_spec _) (R.batchList _) (auxCap _ ℓ) (R.batchList_top _)
    (auxCap_spec _ ℓ hℓ)

def vectorCell : Query (VectorCellReply p D hc cover x y i j) (Option (GeneratorCoset L)) :=
  assemble (A.branches η p i j R.actual) (R.handle p D hc cover e a b x y i j ℓ hℓ)

variable (f : ∀ q, VectorCellReply p D hc cover x y i j q)

theorem vectorCell_exact (hB : (p.atRow i).Nonempty) (hp : 0 < t) :
    answers ((R.vectorCell p D hc cover e a b x y i j ℓ hℓ).run f) =
      (A.batchFamily η p D hc t cover).cell x y (R.corrections D e a b x) η (p.atRow i) (p.atRow j) := by
  refine (A.batchFamily η p D hc t cover).dispatched x y _ η R.actual p.action i j p.atRow (A.projection η p i)
    (A.watcher η p i) R.actual_top (A.observation_card _) p.injective p.equivariant
    (A.row_split η p i) (R.handle p D hc cover e a b x y i j ℓ hℓ) f ?_
  intro q h
  exact (A.batchFamily η p D hc t cover).vectorBranch_exact (B' := p.atRow j)
    x y (R.corrections D e a b x) η R.recover (A.projection η p i) (p.atRow_mem i)
    A.ambient.subtype_injective (A.complement_le _) (R.listedDomain (p.atRow i))
    (A.projectedGenerators η p i R.actual R.actual_top) (A.projectedGenerators_top η p i _ _)
    e a b (R.cyclic (p.atRow i) D b x) (R.cyclic (p.atRow j) D b y)
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 q
    (A.pure (p.atRow i)) (pure_le A.action _) (R.batchTest _) (R.batchTest_spec _)
    (localTest _) (localTest_spec _) (R.batchList _) (auxCap _ ℓ) (R.batchList_top _)
    (auxCap_spec _ ℓ hℓ) f
    (fun u => (A.trimmed_local _ u).trans (R.sizes _)) R.recover_left h rfl hB hp

end GI.Position.Batches.Mixed.Presentation
