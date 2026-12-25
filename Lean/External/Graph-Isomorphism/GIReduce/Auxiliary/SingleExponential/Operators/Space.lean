module

public import GIReduce.Auxiliary.SingleExponential.Operators.Saturation
public import GIReduce.Position.Batches.Canonical
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# A displayed invariant space including the identity

Adjoin the entire scalar line to the computed orbit span. The induced
right action uses the inverse of the given left automorphism. The
selected vector itself certifies escape from the prescribed algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module GI.FiniteAlgebra Submodule GI.Position.Batches

variable {K F G A : Type} [Field K] [Field F] [Group G] [Ring A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    {m n : ℕ} (a : Basis (Fin m) K F) (b : Basis (Fin n) K A)
    (ρ : G →* A ≃ₐ[F] A) (z : A)

def scalarRows (A : Type) [Ring A] [Algebra F A] :=
  (Coordinates.fromBasis a).gens.map (algebraMap F A)

theorem scalar_span :
    rowSpan K (scalarRows a A) = (F ∙ (1 : A)).restrictScalars K := by
  let f := (IsScalarTower.toAlgHom K F A).toLinearMap
  change rowSpan K (((List.finRange m).map a).map f) = _
  rw [row_span_map,rowSpan_basis]
  ext x
  change (∃ c ∈ (⊤ : Submodule K F), f c = x) ↔ x ∈ F ∙ (1 : A)
  rw [mem_span_singleton]
  simp only [Submodule.mem_top,true_and,Algebra.smul_def,mul_one]
  rfl

def induced : LinearRight F G (test ρ z) where
  act g := (ρ g⁻¹).toLinearMap.restrict (invariant ρ z g⁻¹)
  act_one x := Subtype.ext (show ρ (1 : G)⁻¹ x.val = x.val by simp)
  act_mul g t x := Subtype.ext (show ρ (g*t)⁻¹ x.val = ρ t⁻¹ (ρ g⁻¹ x.val) by
    rw [mul_inv_rev,map_mul,AlgEquiv.mul_apply])

theorem induced_apply (g : G) (x : test ρ z) :
    ((induced ρ z).act g x).val = ρ g⁻¹ x.val := rfl

def identity : test ρ z := ⟨1,unit ρ z⟩

theorem fixed_identity (g : G) : (induced ρ z).act g (identity ρ z) = identity ρ z :=
  Subtype.ext (map_one (ρ g⁻¹))

variable [DecidableEq K] (l : List G)

def testRows := orbitRows a b ρ l z ++ scalarRows a A

theorem test_span (hl : listGroup l = ⊤) :
    rowSpan K (testRows a b ρ z l) = (test ρ z).restrictScalars K := by
  rw [testRows,Transport.rowSpan_append,orbit_span a b ρ l z hl,scalar_span,test,
    Submodule.restrictScalars_sup]

def testBasis (hl : listGroup l = ⊤) : IndexedBasis K ((test ρ z).restrictScalars K) :=
  explicitBasis b _ _ (test_span a b ρ z l hl)

theorem test_size (hl : listGroup l = ⊤) :
    (testBasis a b ρ z l hl).1 = m * finrank F (test ρ z) := by
  rw [← native_rank a,Module.finrank_eq_card_basis (testBasis a b ρ z l hl).2,Fintype.card_fin]

end GI.Auxiliary.SingleExponential.Operators.Escape
