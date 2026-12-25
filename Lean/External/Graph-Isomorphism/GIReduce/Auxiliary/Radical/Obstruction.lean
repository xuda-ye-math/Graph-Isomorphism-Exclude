module

public import GITheory.Auxiliary.Radical.Invariant
public import GIReduce.Auxiliary.Radical.Powers

@[expose] public section

/-!
# Test the residue algebra and compute the invariant obstruction
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Obstruction

variable (C : Subalgebra F M)

structure IdealRows (n : ℕ) where
  list : List M
  short : list.length ≤ n*n
  proper : ∃ x ∈ rowSpan F list, ∃ y, x*y ∉ rowSpan F list
  required : ∀ p : Mˣ, Normalizes C p →
    (rowSpan F list).map (LinearMap.mulRight F p.val) = rowSpan F list

inductive Result (n : ℕ) where
  | good (h : IsSemisimpleRing C)
  | bad (o : IdealRows C n)

variable {C} [DecidableEq F] {p k n l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M) (c : Basis (Fin l) F C)

def rows := Lists.products ((List.finRange n).map b)
  ((Computed.radicalRows c d).map C.val.toLinearMap)

theorem span : rowSpan F (rows d b c) = space C := by
  rw [rows,Lists.products_span,rowSpan_basis,Coordinates.rowSpan_image,(Computed.radical c d).2]
  rfl

theorem size : (rows d b c).length ≤ n*n := by
  have := Module.Finite.of_basis b
  have he : finrank F C ≤ finrank F M := Submodule.finrank_le C.toSubmodule
  rw [finrank_eq_card_basis b,finrank_eq_card_basis c,Fintype.card_fin,Fintype.card_fin] at he
  simp only [rows,Lists.products,List.length_map,List.length_product,List.length_finRange]
  exact Nat.mul_le_mul_left _ ((Computed.radical c d).1.trans he)

def test [Finite M] [IsSemisimpleRing M] : Result C n := by
  let := c.equivFun.injective.decidableEq
  let rs := Computed.radicalRows c d
  have hz := Residue.Radical.zero rs (Computed.radical c d).2
  by_cases h : rs.all (fun t => decide (t = 0)) = true
  · exact .good (semisimple_of_zero (hz.mp h))
  · refine .bad ⟨rows d b c,size d b c,?_,?_⟩
    · rw [span]
      exact not_right C (hz.not.mp h)
    · rw [span]
      exact fun _ hp => forced hp

end Obstruction

end GI.Auxiliary.Radical
