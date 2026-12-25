module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Slots
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor

@[expose] public section

/-! # A product of single-slot maps on a tensor decomposition -/

noncomputable section
namespace GIE.Positions

open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
variable {K G T V : Type} [Field K] [Group G] [Group T] [AddCommGroup V] [Module K V]

open Decompose PiTensorProduct
open scoped TensorProduct

variable {I : Type} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    (A : ∀ i, End K (X i))

theorem tensor_ne [Fintype I] (h : ∀ i, A i ≠ 0) :
    PiTensorProduct.map A ≠ 0 := by
  have hu (i : I) : ∃ v, A i v ≠ 0 := by
    by_contra! e
    exact h i (LinearMap.ext e)
  choose u hu using hu
  choose d hd using fun i => Module.Projective.exists_dual_eq_one K (hu i)
  let f := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap d)
  have e : f (PiTensorProduct.map A (tprod K u)) = 1 := by
    simp only [f,map_tprod,lift.tprod,MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply,hd,Finset.prod_const_one]
  intro he
  rw [he,LinearMap.zero_apply,map_zero] at e
  exact zero_ne_one e

theorem tensor_scale [Fintype I] (M : TensorMotion K X G) (g : G)
    (h : ∀ i, ∃ c : Kˣ, ∀ v, A i (M.move g v i) = (c : K) • A i (v i)) :
    ∃ c : Kˣ, ∀ z, (PiTensorProduct.map A) (M.operator g z) =
      (c : K) • (PiTensorProduct.map A) z := by
  choose c hc using h
  refine ⟨∏ i, c i,fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul,map_smul,map_smul,M.pure,map_tprod,map_tprod]
    have e : (fun i => A i (M.move g v i)) = fun i => (c i : K) • A i (v i) :=
      funext fun i => hc i v
    rw [e,MultilinearMap.map_smul_univ,Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add z w hz hw => rw [map_add,map_add,map_add,hz,hw,smul_add]

variable [DecidableEq I]

theorem tensor_partial (l : List I) (hl : l.Nodup) :
    (l.map fun i => slot K X i (A i)).prod =
      PiTensorProduct.map (fun i => if i ∈ l then A i else 1) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.not_mem_nil,ite_false,PiTensorProduct.map_one]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.prod_cons,ih hl]
    change PiTensorProduct.map (atSlot K X i (A i)) * _ = _
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [atSlot,hi]
    · simp [atSlot,h]

end GIE.Positions
