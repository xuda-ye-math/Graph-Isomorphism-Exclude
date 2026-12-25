module

public import GITheory.Vector.Affine.Principal.Layer
public import GIReduce.Vector.Affine.Principal.Inspect

@[expose] public section

/-!
# Centralizer coordinates from two lists of operators

The candidate space and the family to centralize can both be supplied
by redundant lists. Applications include the commutant of the original
action and the center of an intermediate algebra.
-/

namespace GI.Vector.Affine.Matrix

open GI.FiniteAlgebra Module

variable {F A : Type*} [Field F] [DecidableEq F] [Ring A] [Algebra F A]
    (a : Coordinates F A) (xs ys : List A)

def probes : List (A → F) :=
  (ys ×ˢ a.tests).map fun z : A × (A →ₗ[F] F) => ⇑(z.2.comp (commutatorMap F z.1))

def central := kernelRows xs (probes a ys)

theorem lengths : (probes a ys).length = ys.length*a.tests.length ∧
    (central a xs ys).length = xs.length := by
  simp [probes,central,kernelRows_length,List.length_product]

theorem central_iff (T : A) :
    T ∈ rowSpan F (central a xs ys) ↔ T ∈ rowSpan F xs ∧
      ∀ W ∈ rowSpan F ys, W*T = T*W := by
  have hl (c : A → F) (hc : c ∈ probes a ys) : LinearOnSpace ⊤ c := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    exact linearOnSpace_of_linearMap _ _
  rw [central,kernelRows_correct hl le_top]
  apply and_congr_right
  intro _
  constructor
  · intro hh W hw
    have hle : rowSpan F ys ≤ (commutatorMap F T).ker := by
      apply Submodule.span_le.mpr
      intro X hx
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      symm
      apply sub_eq_zero.mp
      exact a.separates (X*T - T*X) (fun c hc =>
        hh _ (List.mem_map.mpr ⟨(X,c),List.mem_product.mpr ⟨hx,hc⟩,rfl⟩))
    exact (sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hw))).symm
  · intro hh c hc
    obtain ⟨⟨X,c⟩,hx,rfl⟩ := List.mem_map.mp hc
    rw [LinearMap.comp_apply,commutatorMap_apply,hh X (row_mem (List.mem_product.mp hx).1),
      sub_self,map_zero]

def data (B : Subalgebra F A) (h : rowSpan F xs = B.toSubmodule) : Coordinates F B where
  gens := xs.attach.map fun x => ⟨x.val,h.le (row_mem x.property)⟩
  tests := a.tests.map fun t => t.comp B.val.toLinearMap
  spans := by
    apply Submodule.map_injective_of_injective B.toSubmodule.subtype_injective
    change (rowSpan F (Coordinates.innerRows xs B.toSubmodule h.le)).map B.toSubmodule.subtype = _
    rw [Coordinates.innerRows_span,Submodule.map_subtype_top,h]
  separates x hx := Subtype.ext
    (a.separates x.val fun t ht => hx _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

omit [DecidableEq F] in
theorem data_lengths (B : Subalgebra F A) (h : rowSpan F xs = B.toSubmodule) :
    (data a xs B h).gens.length = xs.length ∧ (data a xs B h).tests.length = a.tests.length := by
  simp only [data,List.length_map,List.length_attach,and_self]

omit [DecidableEq F] in
theorem data_span {B : Subalgebra F A} (b : Coordinates F B) :
    rowSpan F (b.gens.map B.val.toLinearMap) = B.toSubmodule := by
  rw [Coordinates.rowSpan_image,b.spans]
  exact Submodule.map_subtype_top B.toSubmodule

end GI.Vector.Affine.Matrix
