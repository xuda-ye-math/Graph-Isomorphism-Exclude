module

public import GIReduce.Position.Batches.Span

@[expose] public section

/-!
# Coordinates on a subspace given by row lists

Lifting a spanning list to its own span retains the original order.
An independent list also supplies a basis. In particular the computed
cyclic rows yield a basis, and its endomorphism basis has the square
of the computed length.
-/

noncomputable section

namespace GI.Position.Batches

open GI.FiniteAlgebra Module MulOpposite

variable {F V Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Z] [Module F Z] {U : Submodule F V} (rs : List V)
  (hr : rowSpan F rs = U)

def internalRows : List U :=
  rs.pmap (P := fun x => x ∈ U) (fun x hx => ⟨x,hx⟩) (fun _ hx => hr.le (row_mem hx))

theorem internalRows_length : (internalRows rs hr).length = rs.length := List.length_pmap

theorem internalRows_val : (internalRows rs hr).map U.subtype = rs := by
  rw [internalRows,List.map_pmap]
  exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)

theorem row_span_map (f : V →ₗ[F] Z) : rowSpan F (rs.map f) = (rowSpan F rs).map f := by
  rw [rowSpan,rowSpan,Submodule.map_span]
  congr 1
  ext x
  exact List.mem_map

theorem internalRows_span : rowSpan F (internalRows rs hr) = ⊤ := by
  apply Submodule.map_injective_of_injective U.subtype_injective
  rw [← row_span_map,internalRows_val,Submodule.map_subtype_top,hr]

def rowsBasis (hi : LinearIndependent F rs.get) : Basis (Fin rs.length) F U :=
  (Basis.span hi).map (LinearEquiv.ofEq _ _ ((rowSpan_range _).symm.trans hr))

theorem rowsBasis_apply (hi : LinearIndependent F rs.get) (i : Fin rs.length) :
    (rowsBasis rs hr hi i).val = rs.get i := by
  rw [rowsBasis,Basis.map_apply,Basis.span_apply]
  rfl

def rowEndBasis {n : ℕ} (b : Basis (Fin n) F V) : Basis (Fin (n*n)) F (RowEnd F V) :=
  (b.end.reindex finProdFinEquiv).map (opLinearEquiv F)

namespace Context

variable {H C : Type*} [Group H] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V] [DecidableEq F] (D : Context F H V C)
  {n : ℕ} (b : Basis (Fin n) F V) (gs : List H) (x : V)
  {Y : Subgroup H} (hg : listGroup gs = Y)

def spanBasis : Basis (Fin (D.spanRows b gs x).length) F (D.orbitSpan Y x) :=
  rowsBasis _ (D.spanRows_correct b gs x hg).2.2 (D.spanRows_correct b gs x hg).2.1

theorem spanBasis_apply (i : Fin (D.spanRows b gs x).length) :
    (D.spanBasis b gs x hg i).val = (D.spanRows b gs x).get i :=
  rowsBasis_apply _ _ _ _

end Context
end GI.Position.Batches
