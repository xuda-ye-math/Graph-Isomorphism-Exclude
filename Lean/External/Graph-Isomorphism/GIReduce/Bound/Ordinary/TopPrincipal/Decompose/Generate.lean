module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Slots

@[expose] public section

/-!
# Generation by the coordinate algebras

Products of coordinate operators give any tensor of linear maps.
The rank one maps attached to the coordinates of a product basis are
linear combinations of these products, even with no slots.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module PiTensorProduct
open scoped TensorProduct

variable {X : Type} [DecidableEq X] (F : Type) [Field F] (V : X → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

variable {F V} (C : Subalgebra F (End F (⨂[F] i, V i)))

private theorem map_mem_aux (hc : ∀ i A, slot F V i A ∈ C)
    (f : ∀ i, End F (V i)) (s : Finset X) :
    PiTensorProduct.map (fun i => if i ∈ s then f i else 1) ∈ C := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty,ite_false,PiTensorProduct.map_one] using C.one_mem
  | @insert j s hj ih =>
    have h := C.mul_mem (hc j (f j)) ih
    change PiTensorProduct.map (Function.update (fun i => (1 : End F (V i))) j (f j)) *
      PiTensorProduct.map (fun i => if i ∈ s then f i else 1) ∈ C at h
    rw [← PiTensorProduct.map_mul] at h
    convert h using 2
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Finset.mem_insert_self,ite_true,Function.update_self,hj,ite_false,mul_one]
    simp only [Finset.mem_insert,hi,false_or,Function.update_of_ne hi,one_mul]

variable [Fintype X]

theorem map_mem (hc : ∀ i A, slot F V i A ∈ C) (f : ∀ i, End F (V i)) :
    PiTensorProduct.map f ∈ C := by
  simpa only [Finset.mem_univ,ite_true] using map_mem_aux C hc f Finset.univ

private theorem coord_mem (hc : ∀ i A, slot F V i A ∈ C)
    {I : X → Type} (b : ∀ i, Basis (I i) F (V i)) (p : ∀ i, I i)
    (t : ⨂[F] i, V i) :
    ((Basis.piTensorProduct b).coord p).smulRight t ∈ C := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    convert C.smul_mem (map_mem C hc fun i => ((b i).coord (p i)).smulRight (v i)) c using 1
    ext x
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.smulRight_apply,Basis.coord_apply,
      Basis.piTensorProduct_repr_tprod_apply,LinearMap.smul_apply,map_tprod,
      MultilinearMap.map_smul_univ]
    exact smul_comm _ _ _
  | add x y hx hy =>
    convert C.add_mem hx hy using 1
    ext u
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.smulRight_apply,
      LinearMap.add_apply,smul_add]

theorem generate [∀ i, Module.Finite F (V i)] (hc : ∀ i A, slot F V i A ∈ C) : C = ⊤ := by
  classical
  let b := fun i => finBasis F (V i)
  let B := Basis.piTensorProduct b
  refine top_unique fun A _ => ?_
  have h : A = ∑ p, (B.coord p).smulRight (A (B p)) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply,Basis.coord_apply,← map_smul,← map_sum,B.sum_repr]
  rw [h]
  exact C.sum_mem fun p _ => coord_mem C hc b p _

end GI.Vector.Coordinates.Decompose
