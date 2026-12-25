module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Pairs

@[expose] public section

/-!
# Semantic and physical alternatives of the radical test

A nonzero row in the radical of the matched residue algebra triggers
a cut. In that case the obstruction consists of all products of a
residue basis vector with one of the radical rows in displayed order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace RadicalTest

section

variable {p n m : ℕ} [Fact p.Prime] {M : Type} [Ring M] [Algebra (ZMod p) M]
    [Finite M] [IsSemisimpleRing M] {C : Subalgebra (ZMod p) M}
    (b : Basis (Fin n) (ZMod p) M) (c : Basis (Fin m) (ZMod p) C)

theorem bad_iff :
    (∃ o, Obstruction.test (Double.Base.prime p) b c = .bad o) ↔
    ¬ ∀ i, (Computed.radicalRows c (Double.Base.prime p)).get i = 0 := by
  let _ := c.equivFun.injective.decidableEq
  unfold Obstruction.test
  dsimp only
  split
  next h =>
    have t : ∀ y ∈ Computed.radicalRows c (Double.Base.prime p), y = 0 := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h
    exact iff_of_false (by simp) (fun hn => hn fun _ => t _ (List.get_mem _ _))
  next h =>
    refine iff_of_true ⟨_,rfl⟩ ?_
    intro t
    apply h
    rw [List.all_eq_true]
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    rw [decide_eq_true_eq]
    exact t i

theorem list (o : Obstruction.IdealRows C n)
    (ho : Obstruction.test (Double.Base.prime p) b c = .bad o) :
    o.list = Obstruction.rows (Double.Base.prime p) b c := by
  unfold Obstruction.test at ho
  dsimp only at ho
  split at ho
  · contradiction
  · cases ho
    rfl

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}

theorem nonzero (h : Shown Γ b) {l : ∀ i, List (V i)}
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Num Γ (fun i => bit (¬ ∀ j, (l i).get j = 0)) := by
  let d := fun i => (l i).length
  have e := Nonunit.is_zero (Γ := Γ.bindFin d)
    (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => axes (b z.1)) (fun z => (l z.1).get z.2) (h.entries hl)
  exact bit_not (allFin (P := fun i j => (l i).get j = 0) (Elimination.count hl) e)

theorem rows {m : α → ℕ} {M : α → Type} [∀ i, Ring (M i)]
    [∀ i, Algebra (ZMod (p i)) (M i)] [∀ i, Finite (M i)] [∀ i, IsSemisimpleRing (M i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (M i)}
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Nonunit.Visible Γ a) (hc : Nonunit.Visible Γ c)
    (ht : Map Γ c a (fun i => (C i).val.toLinearMap))
    (o : ∀ i, Obstruction.IdealRows (C i) (n i))
    (ho : ∀ i, Obstruction.test (Double.Base.prime (p i)) (a i) (c i) = .bad (o i)) :
    Word Γ (fun i => matrix (a i) (o i).list) := by
  have l := ht.pushRows _ (BasisRAM.Residue.radical hc)
  apply (products h _ _ ht.target.basis l).congr
  exact fun i => congrArg (matrix (a i)) (list (a i) (c i) (o i) (ho i)).symm

end RadicalTest

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem bad : Num Γ (fun i => bit ((k i).obstructed (r i) (j i))) := by
  have e := RadicalTest.nonzero (h.base hj).source (BasisRAM.Residue.radical (h.baseRing hj))
  apply e.congr
  intro i
  let _ := (k i).residueFinite (r i)
  let _ := (k i).residueSimple (r i)
  exact congrArg bit (propext (RadicalTest.bad_iff ((k i).residueBasis (r i)).2
    ((k i).baseBasis (r i) (j i)).2).symm)

theorem obstacle (o : ∀ i, (k i).ObstacleRows (r i) (j i))
    (ho : ∀ i, (k i).obstruction (r i) (j i) = .bad (o i)) :
    Word Γ (fun i => matrix ((k i).residueBasis (r i)).2 (o i).list) := by
  let _ : ∀ i, Finite ((k i).residueRing (r i)) := fun i => (k i).residueFinite (r i)
  let _ : ∀ i, IsSemisimpleRing ((k i).residueRing (r i)) := fun i => (k i).residueSimple (r i)
  exact RadicalTest.rows (C := fun i => ((k i).stage (r i) (j i)).base)
    h.semisimple (h.baseRing hj) (h.base hj) o ho

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
