module

public import GIReduce.Position.Batches.Mixed.Generators
public import GIReduce.Position.Batches.OrdinaryTrace

@[expose] public section

/-!
# A complete mixed batch entry for ordinary transport

Choose a row transporter and split its stabilizer by the actual cut
observation. The independent subgroup in each branch is the projected
kernel on the retained complement. All branches share the same three
types of question and their answers merge to the exact cell.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Layout

open Tables WreathAction GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (A : Layout G X ι) (η : L →* A.ambient)
  (p : Roster ((subsets A.action).comap η)) (i j : p.Index)
  (D : Context F A.ambient V C) (hc : A.LocalCommutes D) (t : ℕ)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)

abbrev batchFamily : Family D A.action t :=
  A.family D hc t {B | B ∈ p.points} cover .budget


variable [DecidableEq G] (x y : V) (E : (A.batchFamily η p D hc t cover).Choices x) (r : A.ambient → L)
  (s : List L) (xs : List (p.atRow i)) [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (ms : List (A.batch (p.atRow i)))
  (hr : rowSpan F rs = (A.batchFamily η p D hc t cover).space x (p.atRow i)) (ht : rowSpan F ts = (A.batchFamily η p D hc t cover).space y (p.atRow j))

abbrev cellReply := (A.batchFamily η p D hc t cover).OrdinaryReply x (B := p.atRow i) (A.projection η p i)

def cellProgram : Query (A.cellReply η p i D hc t cover x) (Option (GeneratorCoset L)) :=
  assemble (A.branches η p i j s)
    ((A.batchFamily η p D hc t cover).ordinaryScan x y E η r (B := p.atRow i) (B' := p.atRow j)
      (A.projection η p i) (p.atRow_mem i) xs e a b rs ts ms hr ht)

variable [Finite G] [Finite L] (f : ∀ q, A.cellReply η p i D hc t cover x q)
  (hs : listGroup s = ⊤) (hx : ∀ u, u ∈ xs) (hn : xs.length = Nat.card (p.atRow i))
  (hl : ∀ u, Nat.card (A.locals (A.color u)) ≤ 2^t)

include hs hx hn hl

theorem cellProgram_exact (hi : Function.LeftInverse r η) (hm : ∀ l, l ∈ ms)
    (hB : (p.atRow i).Nonempty) (hp : 0 < t) :
    answers ((A.cellProgram η p i j D hc t cover x y E r s xs e a b rs ts ms hr ht).run f) =
      (A.batchFamily η p D hc t cover).cell x y E η (p.atRow i) (p.atRow j) := by
  refine (A.batchFamily η p D hc t cover).dispatched x y E η s p.action i j p.atRow (A.projection η p i)
    (A.watcher η p i) hs (A.observation_card _) p.injective p.equivariant
    (A.row_split η p i) _ f ?_
  intro q h
  exact (A.batchFamily η p D hc t cover).ordinaryScan_correct x y E η r (B := p.atRow i) (B' := p.atRow j)
    (A.projection η p i) (p.atRow_mem i) xs e a b rs ts ms hr ht q f hx hn
    (fun u => (A.trimmed_local _ u).trans (hl _)) hi h hm rfl hB hp

theorem cellProgram_children :
    (((A.cellProgram η p i j D hc t cover x y E r s xs e a b rs ts ms hr ht).requests f).filterMap
      Sum.getLeft?).length ≤ 48^(p.atRow i).card * 2^charge (Nat.card (p.atRow i)) t := by
  rw [cellProgram]
  refine (Stages.assemble_first f _ _ _ (fun q _ => ?_)).trans
    (Nat.mul_le_mul_right _ (A.branches_length η p i j s hs))
  exact (A.batchFamily η p D hc t cover).ordinaryScan_children x y E η r (B := p.atRow i) (B' := p.atRow j)
    (A.projection η p i) (p.atRow_mem i) xs e a b rs ts ms hr ht q f hx hn
    (fun u => (A.trimmed_local _ u).trans (hl _))

theorem cellProgram_count :
    ((A.cellProgram η p i j D hc t cover x y E r s xs e a b rs ts ms hr ht).requests f).length ≤
      48^(p.atRow i).card * (2^charge (Nat.card (p.atRow i)) t +
        ms.length * (2^rowLog (Nat.card (p.atRow i)) t + 1)) := by
  rw [cellProgram]
  refine (assemble_count _ _ f _ (fun q _ => ?_)).trans
    (Nat.mul_le_mul_right _ (A.branches_length η p i j s hs))
  exact (A.batchFamily η p D hc t cover).ordinaryScan_count x y E η r (B := p.atRow i) (B' := p.atRow j)
    (A.projection η p i) (p.atRow_mem i) xs e a b rs ts ms hr ht q f hx hn
    (fun u => (A.trimmed_local _ u).trans (hl _))

end GI.Position.Batches.Mixed.Layout
