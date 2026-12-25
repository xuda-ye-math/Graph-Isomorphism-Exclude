module

public import GIReduce.Position.Budget.VectorCell
public import GIReduce.Position.Budget.Volumes

@[expose] public section

/-!
# Request counts on a complete vector cell

Only the auxiliary count depends on the local order product. The
recursive count and pair count use the number of cut branches.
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
  (f : ∀ q, VectorCellReply p D hc cover x y i j q)
  (sc : Scales) (hd : Nat.card (p.atRow i) ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2)

open Stages

include hd ht in
theorem handle_prices (q : GeneratorCoset L) :
    let log := (R.handle p D hc cover e a b x y i j ℓ hℓ q).requests f
    (log.filterMap Sum.getLeft?).length ≤ auxCap (p.atRow i) ℓ ∧
    (log.filterMap vectorPick).length ≤ 2^(vectorConstant * sc.r^4) ∧
    (log.filterMap pairPick).length ≤ 2^(24*(p.atRow i).card+9) + 1 := by
  have h := (A.batchFamily η p D hc t cover).vectorBranch_prices (B' := p.atRow j)
    x y (R.corrections D e a b x) η R.recover (A.projection η p i) (p.atRow_mem i)
    A.ambient.subtype_injective (A.complement_le _) (R.listedDomain (p.atRow i))
    (A.projectedGenerators η p i R.actual R.actual_top) (A.projectedGenerators_top η p i _ _)
    e a b (R.cyclic (p.atRow i) D b x) (R.cyclic (p.atRow j) D b y)
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 q
    (A.pure (p.atRow i)) (pure_le A.action _) (R.batchTest _) (R.batchTest_spec _)
    (localTest _) (localTest_spec _) (R.batchList _) (auxCap _ ℓ) (R.batchList_top _)
    (auxCap_spec _ ℓ hℓ) f (fun u => (A.trimmed_local _ u).trans (R.sizes _)) sc hd ht
  rw [Fintype.card_coe] at h
  exact partition_bounds h

include hd ht in
theorem vectorCell_prices :
    let log := (R.vectorCell p D hc cover e a b x y i j ℓ hℓ).requests f
    let B := p.atRow i
    (log.filterMap Sum.getLeft?).length ≤ 48^B.card * auxCap B ℓ ∧
    (log.filterMap vectorPick).length ≤ 48^B.card * 2^(vectorConstant * sc.r^4) ∧
    (log.filterMap pairPick).length ≤ 48^B.card * (2^(24*B.card+9) + 1) := by
  have h := R.handle_prices p D hc cover e a b x y i j ℓ hℓ f sc hd ht
  have hn := A.branches_length η p i j R.actual R.actual_top
  exact ⟨assemble_selected _ _ _ _ hn (fun q => (h q).1),
    assemble_selected _ _ _ _ hn (fun q => (h q).2.1),
    assemble_selected _ _ _ _ hn (fun q => (h q).2.2)⟩

def calls (sc : Scales) (r : ℕ) := 48^r * 2^(vectorConstant*sc.r^4)
def combined (sc : Scales) (B : Finset X) (ℓ : X → ℕ) :=
  48^B.card * auxCap B ℓ + calls sc B.card + 48^B.card * (2^(24*B.card+9) + 1)

include hd ht in
theorem vectorCell_count :
    ((R.vectorCell p D hc cover e a b x y i j ℓ hℓ).requests f).length ≤ combined sc (p.atRow i) ℓ := by
  have h := R.vectorCell_prices p D hc cover e a b x y i j ℓ hℓ f sc hd ht
  rw [request_partition]
  exact Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2

end GI.Position.Batches.Mixed.Presentation
