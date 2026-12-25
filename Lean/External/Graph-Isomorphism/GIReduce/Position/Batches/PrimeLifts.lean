module

public import GIReduce.Position.Batches.PrimeCorrection

@[expose] public section

/-! # Normalize the correcting units of the eligible subgroup -/

noncomputable section
set_option autoImplicit false

namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) {M : Subgroup H}
  [DecidableEq F] {U : Submodule F V} (hr : rowSpan F rs = U)

include hr in
theorem primeStabilizes_iff (l : M) :
    (D.primeCorrection d a b rs rs l.val).isSome ↔ l.val ∈ D.batchGroup M U := by
  rw [D.primeCorrection_iff,hr,D.batchGroup_iff,and_iff_right l.property]
  rfl

include hr in
def primeLifts [DecidableEq H] (M : Subgroup H) : D.Corrections M U where
  coeff g := if g = 1 then 1 else (D.primeCorrection d a b rs rs g.val).getD 1
  identity := by simp
  carries g := by
    split
    · subst g
      rw [Subgroup.coe_one,D.move_id]
      exact Submodule.map_id U
    · let l : M := ⟨g.val,g.property.1⟩
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((D.primeStabilizes_iff d a b rs hr l).mpr g.property)
      change D.primeCorrection d a b rs rs g.val = some u at hu
      have he := D.primeCorrection_some d a b rs rs g.val hu
      rw [hr] at he
      rw [hu]
      exact he

end GI.Position.Batches.Context
