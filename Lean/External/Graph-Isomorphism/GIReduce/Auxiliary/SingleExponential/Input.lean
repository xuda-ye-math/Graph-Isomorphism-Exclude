module

public import GITheory.Auxiliary.SingleExponential.Pair
public import GIReduce.Auxiliary.Scan
public import GIReduce.Auxiliary.SingleExponential.Recursion.Input
public import GITheory.Group.Maps.Normal

@[expose] public section

/-!
# Inputs and exact outputs for a single subspace

A span reply carries an actual coefficient unit for the representative.
A two-correction request records the same faithful permutation domain,
bases of both algebras and two vectors. The recursion charges the
dimension over its initial field and translates inside the original group.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u

variable {F A B : Type*} {V C : Type u} {G X : Type} [Field F] [Group G]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V] [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V]
  [IsScalarTower F Aᵐᵒᵖ V] [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V]
  [IsScalarTower F Bᵐᵒᵖ V]

structure Corrected (q : Input F G X V C) where
  answer : Option (GeneratorCoset G × Cˣ)
  exact : answers (answer.map Prod.fst) = q.solutions
  short : BudgetTest.Short (answer.map Prod.fst)
  carries : ∀ a u, answer = some (a,u) →
    (rowSpan F q.source).map (q.D.move a.rep u).toLinearMap = rowSpan F q.target

namespace Corrected

variable {q : Input F G X V C} (r : Corrected q)

def forget : q.Reply := ⟨r.answer.map Prod.fst,r.exact,r.short⟩

theorem none_iff : r.answer = none ↔ q.solutions = ∅ := by
  rw [← r.exact]
  cases r.answer with
  | none => exact iff_of_true rfl rfl
  | some v =>
    exact iff_of_false (by simp) fun h =>
      Set.notMem_empty v.1.rep (h ▸ (show v.1.rep ∈ answers ((some v).map Prod.fst) from
        mem_rightSet_self _ _))

theorem generators [Fintype X] {a : GeneratorCoset G} {u : Cˣ} (h : r.answer = some (a,u)) :
    a.generators.length ≤ Fintype.card X * Fintype.card X := by
  have bound := r.short a (by rw [h]; rfl)
  have hz := card_le_degree_pow q.actionOn q.injective
  rw [Nat.card_eq_fintype_card (α := X)] at hz
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (bound.trans hz)

end Corrected

structure PairInput (F : Type*) (G X : Type) (V A B : Type*) [Field F] [Group G]
    [AddCommGroup V] [Module F V] [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V]
    [IsScalarTower F Aᵐᵒᵖ V] [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V]
    [IsScalarTower F Bᵐᵒᵖ V] where
  letters : Tables.Subset.Domain X
  action : G →* Equiv.Perm X
  faithful : Function.Injective action
  gens : List G
  top : listGroup gens = ⊤
  P : Pair F G V A B
  m : ℕ
  n : ℕ
  l : ℕ
  a : Basis (Fin m) F A
  b : Basis (Fin n) F V
  c : Basis (Fin l) F B
  source : V
  target : V

namespace PairInput

variable (q : PairInput F G X V A B)

abbrev solutions := q.P.solutions q.source q.target

abbrev Reply := Normalization.Output q.solutions

variable [DecidableEq G] [Fintype X] [DecidableEq X]

def read (degree : ℕ) (hd : 0 < degree) (hn : 0 < q.n) : Recursion.Instance where
  G := G
  X := X
  π := q.action
  D := ⟨q.letters,q.faithful⟩
  T := q.solutions
  ht := q.P.ternary _ _
  M := q.n * degree
  hM := Nat.mul_pos hn hd

theorem restore (degree : ℕ) (hd : 0 < degree) (hn : 0 < q.n) (K : Subgroup G) (z : G) :
    (fun g : K => g.val * z) '' (q.P.pull K.subtype).solutions q.source
      ((q.P.D.action.act z).symm q.target) = (q.read degree hd hn).target K z := by
  rw [q.P.translated]
  exact (q.read degree hd hn).restore K z

end PairInput

end GI.Auxiliary.SingleExponential
