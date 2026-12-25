module

public import GITheory.Auxiliary.Tail
public import GIReduce.Position.Batches.SpanTest
public import GIReduce.Position.Budget.SpanPlan
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# Auxiliary subspace transport on an explicit permutation group

Only a single subspace on each side is needed for the vector recursion.
The acting group is given faithfully on the listed letters and the
coefficient algebra can be noncommutative. A response includes the full
solution coset and a short generating set.
-/

namespace GI.Auxiliary

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u w

variable {F : Type w} {S X : Type} {V C : Type u} [Field F] [Group S]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V]

structure Input (F : Type w) (S X : Type) (V C : Type u) [Field F] [Group S]
    [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
    [IsScalarTower F Cᵐᵒᵖ V] where
  letters : Tables.Subset.Domain X
  action : S →* Equiv.Perm X
  faithful : Function.Injective action
  gens : List S
  top : listGroup gens = ⊤
  D : Context F S V C
  m : ℕ
  n : ℕ
  a : Basis (Fin m) F C
  b : Basis (Fin n) F V
  source : List V
  target : List V

namespace Input

variable (q : Input F S X V C)

def solutions := {g | q.D.aligns (rowSpan F q.source) (rowSpan F q.target) g}

theorem ternary : TernaryClosed q.solutions := by
  let U := rowSpan F q.source
  let W := rowSpan F q.target
  let L : Subgroup S := ⊤
  have he (x : L) : x ∈ q.D.alignSet L U W 1 ↔ x.val ∈ q.solutions := by
    rw [Context.alignSet,Set.mem_ofPred_eq,mul_one]
    rfl
  intro g h k hg hh hk
  let u (z : S) : L := ⟨z,Subgroup.mem_top _⟩
  exact (he (u g * (u h)⁻¹ * u k)).mp (q.D.alignSet_ternary L U W 1
    ((he (u g)).mpr hg) ((he (u h)).mpr hh) ((he (u k)).mpr hk))

structure Reply where
  answer : Option (GeneratorCoset S)
  sound : answers answer = q.solutions
  short : BudgetTest.Short answer

end Input

abbrev Solver (F : Type w) [Field F] :=
  ∀ {S X : Type} [Group S] [DecidableEq S] [Fintype X] [DecidableEq X]
    {V C : Type u} [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
    [IsScalarTower F Cᵐᵒᵖ V] (q : Input F S X V C), q.Reply

end GI.Auxiliary
