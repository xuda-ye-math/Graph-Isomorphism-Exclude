module

public import GIReduce.Position.Batches.Generated
public import GIReduce.Position.Batches.SpanTest

@[expose] public section

/-!
# Computing the induced coefficient algebra

For each spanning row, apply a variable coefficient, reduce modulo
the span and read all residual coordinates. The resulting homogeneous
system cuts out exactly the preserving coefficients. Restricting its
spanning rows gives a generating list for the induced algebra as a
vector space, even when the original action has a kernel.
-/

noncomputable section

namespace GI.Position.Batches

open GI.FiniteAlgebra Module MulOpposite

variable {F V C : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [DecidableEq F]
  {m n : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) {U : Submodule F V} (hr : rowSpan F rs = U)

def preservationTests (C : Type*) [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
    [IsScalarTower F Cᵐᵒᵖ V] : List (C →ₗ[F] F) :=
  let c := Coordinates.fromBasis b
  let r := reduceRows rs c.tests
  let e := (Context.coeffAction F C V).toLinearMap.comp (opLinearEquiv F).toLinearMap
  (rs ×ˢ c.tests).map fun z => z.2.comp (r.comp ((LinearMap.applyₗ z.1).comp e))

theorem preservationTests_length :
    (preservationTests b rs C).length = rs.length*n := by
  simp [preservationTests,Coordinates.fromBasis,List.length_product]

theorem preservationTests_iff (u : C) :
    (∀ f ∈ preservationTests b rs C, f u = 0) ↔ u ∈ preserving C (rowSpan F rs) := by
  let c := Coordinates.fromBasis b
  let r := reduceRows rs c.tests
  constructor
  · intro h
    have hle : rowSpan F rs ≤ (rowSpan F rs).comap (Context.coeffAction F C V (op u)) := by
      apply Submodule.span_le.mpr
      intro v hv
      apply (Transport.reduceRows_iff c rs _).mp
      apply c.separates
      intro l hl
      exact h _ (List.mem_map.mpr ⟨(v,l),List.mem_product.mpr ⟨hv,hl⟩,rfl⟩)
    exact fun _ hv => hle hv
  · intro h f hf
    obtain ⟨⟨v,l⟩,hl,rfl⟩ := List.mem_map.mp hf
    have hz := (Transport.reduceRows_iff c rs _).mpr (h v (row_mem (List.mem_product.mp hl).1))
    change l (r (op u • v)) = 0
    exact (congrArg l hz).trans (map_zero l)

def preservingRows : List C :=
  kernelRows ((List.finRange m).map a) ((preservationTests b rs C).map fun (l : C →ₗ[F] F) => ⇑l)

theorem preservingRows_length : (preservingRows a b rs).length = m := by
  rw [preservingRows,kernelRows_length,List.length_map,List.length_finRange]

include hr in
theorem preservingRows_span :
    rowSpan F (preservingRows a b rs) = (preserving C U).toSubmodule := by
  let fs := (preservationTests b rs C).map fun (l : C →ₗ[F] F) => ⇑l
  have h (f : C → F) (hf : f ∈ fs) : LinearOnSpace ⊤ f := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap l _
  ext u
  change u ∈ rowSpan F (kernelRows ((List.finRange m).map a) fs) ↔ u ∈ preserving C U
  rw [kernelRows_correct h le_top,rowSpan_basis,and_iff_right Submodule.mem_top,← hr,
    ← preservationTests_iff]
  exact List.forall_mem_map

def inducedRows : List (RowEnd F U) :=
  (internalRows _ (preservingRows_span a b rs hr)).map (restrictHom C U).toLinearMap

theorem inducedRows_length : (inducedRows a b rs hr).length = m := by
  rw [inducedRows,List.length_map,internalRows_length,preservingRows_length]

theorem inducedRows_span : rowSpan F (inducedRows a b rs hr) = (induced C U).toSubmodule := by
  rw [inducedRows,row_span_map,internalRows_span,Submodule.map_top]
  rfl

end GI.Position.Batches
