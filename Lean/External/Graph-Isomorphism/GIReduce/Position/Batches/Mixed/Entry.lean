module

public import GIReduce.Position.Batches.Mixed.Presentation

@[expose] public section

/-!
# Computing one ordinary entry from a mixed presentation

The only external operations in the dialogue are recursive mixed
transport and intersections of two generator cosets. The number of
recursive calls is independent of the length of the batch enumeration.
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
  (x y : V) (i j : p.Index)

def entry : Query (A.cellReply η p i D hc t cover x) (Option (GeneratorCoset L)) :=
  A.cellProgram η p i j D hc t cover x y (R.corrections D e a b x) R.recover R.actual
    (R.listed (p.atRow i)) e a b (R.cyclic (p.atRow i) D b x) (R.cyclic (p.atRow j) D b y)
    (R.elements (p.atRow i)) (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2

variable [Finite G] [Finite L] (f : ∀ q, A.cellReply η p i D hc t cover x q)

theorem entry_exact (hB : (p.atRow i).Nonempty) (hp : 0 < t) :
    answers ((R.entry p D hc cover e a b x y i j).run f) =
      (A.batchFamily η p D hc t cover).cell x y (R.corrections D e a b x) η
        (p.atRow i) (p.atRow j) :=
  A.cellProgram_exact η p i j D hc t cover x y _ _ _ _ e a b _ _ _
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 f R.actual_top
    (R.listed_complete _) (R.listed_length _) R.sizes R.recover_left (R.elements_complete _) hB hp

def children (d t : ℕ) := 48^d * 2^charge d t

def requests (d t : ℕ) := 48^d * (2^charge d t + Layout.cap d t * (2^rowLog d t + 1))

theorem entry_children :
    (((R.entry p D hc cover e a b x y i j).requests f).filterMap Sum.getLeft?).length ≤
      children (p.atRow i).card t := by
  have h := A.cellProgram_children η p i j D hc t cover x y
    (R.corrections D e a b x) R.recover R.actual (R.listed _) e a b (R.cyclic _ D b x) (R.cyclic _ D b y) (R.elements _)
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 f R.actual_top
    (R.listed_complete _) (R.listed_length _) R.sizes
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

theorem entry_count :
    ((R.entry p D hc cover e a b x y i j).requests f).length ≤ requests (p.atRow i).card t := by
  have h := A.cellProgram_count η p i j D hc t cover x y
    (R.corrections D e a b x) R.recover R.actual (R.listed _) e a b (R.cyclic _ D b x) (R.cyclic _ D b y) (R.elements _)
    (R.cyclic_spec _ D b _).2.2 (R.cyclic_spec _ D b _).2.2 f R.actual_top
    (R.listed_complete _) (R.listed_length _) R.sizes
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (R.elements_length _)) _))

end GI.Position.Batches.Mixed.Presentation
