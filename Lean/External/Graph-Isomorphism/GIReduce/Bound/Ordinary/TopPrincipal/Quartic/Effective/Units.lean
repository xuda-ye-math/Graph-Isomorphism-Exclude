module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Decomposition

@[expose] public section

/-!
# Reading a global tensor matrix unit as a product of local ones

The order of the supplied slot list is used literally. For a complete
list without repetitions this product has one nonzero entry in the
tensor basis. The same statement includes the empty product.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Units

open Module PiTensorProduct GI.FiniteAlgebra
open scoped TensorProduct

variable {F U J : Type} [Field F] [AddCommGroup U] [Module F U]

def matrix (a : Basis J F U) (j k : J) : End F U := (a.coord k).smulRight (a j)

theorem on_basis [DecidableEq J] (a : Basis J F U) (j k l : J) :
    matrix a j k (a l) = if l = k then a j else 0 := by
  by_cases h : l = k <;> simp [matrix,Basis.coord_apply,h]

variable {X G : Type} [Group G] [DecidableEq X] {V : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ι : X → Type} (b : ∀ i, Basis (ι i) F (V i))

omit [DecidableEq X] in
theorem tensor_matrix [Fintype X] [∀ i, DecidableEq (ι i)] (j k : ∀ i, ι i) :
    PiTensorProduct.map (fun i => matrix (b i) (j i) (k i)) =
      matrix (Basis.piTensorProduct b) j k := by
  apply (Basis.piTensorProduct b).ext
  intro l
  rw [on_basis,Basis.piTensorProduct_apply,map_tprod]
  by_cases h : l = k
  · subst l
    simp only [on_basis,ite_true,Basis.piTensorProduct_apply]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (tprod F).map_coord_zero i (by rw [on_basis,ite_eq_right hi])

variable {ρ : LinearRight F G U} {π : G →* Equiv.Perm X} (S : System ρ π V)

def product (xs : List X) (j k : ∀ i, ι i) : End F U :=
  (xs.map (fun i => S.f i (matrix (b i) (j i) (k i)))).prod

variable [Fintype X] [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

abbrev tensorIso : U ≃ₗ[F] ⨂[F] i, V i := S.realization.choose

private theorem unit_slot (x : X) (a : End F (V x)) :
    LinearEquiv.conjAlgEquiv F (tensorIso S) (S.f x a) = slot F V x a :=
  S.realization.choose_spec.1 x a

private theorem partial_product (xs : List X) (h : xs.Nodup) (j k : ∀ i, ι i) :
    LinearEquiv.conjAlgEquiv F (tensorIso S) (product b S xs j k) =
      PiTensorProduct.map (fun i => if i ∈ xs then matrix (b i) (j i) (k i) else 1) := by
  induction xs with
  | nil =>
    simp only [product,List.map_nil,List.prod_nil,map_one,List.not_mem_nil,ite_false]
    exact PiTensorProduct.map_one.symm
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp h
    have he : product b S (i :: xs) j k =
        S.f i (matrix (b i) (j i) (k i)) * product b S xs j k := by
      rw [product,List.map_cons,List.prod_cons,product]
    rw [he,map_mul,unit_slot,ih hn]
    change PiTensorProduct.map
      (Function.update (fun u => (1 : End F (V u))) i (matrix (b i) (j i) (k i))) *
      PiTensorProduct.map _ = _
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext u
    by_cases hu : u = i
    · subst u
      simp only [Function.update_self,hi,ite_false,List.mem_cons_self,ite_true,mul_one]
    simp only [Function.update_of_ne hu,one_mul,List.mem_cons,hu,false_or]

theorem conjugate [∀ i, DecidableEq (ι i)] (xs : List X) (h : xs.Nodup)
    (hx : ∀ i, i ∈ xs) (j k : ∀ i, ι i) :
    LinearEquiv.conjAlgEquiv F (tensorIso S) (product b S xs j k) =
      matrix (Basis.piTensorProduct b) j k := by
  rw [partial_product b S xs h,← tensor_matrix]
  simp only [hx,ite_true]

theorem evaluate [∀ i, DecidableEq (ι i)] (xs : List X) (h : xs.Nodup)
    (hx : ∀ i, i ∈ xs) (j k : ∀ i, ι i) (x : U) :
    product b S xs j k x = (Basis.piTensorProduct b).repr ((tensorIso S) x) k •
      (tensorIso S).symm (Basis.piTensorProduct b j) := by
  apply (tensorIso S).injective
  have he := LinearMap.congr_fun (conjugate b S xs h hx j k) ((tensorIso S) x)
  change (tensorIso S) (product b S xs j k ((tensorIso S).symm ((tensorIso S) x))) =
    _ at he
  rw [LinearEquiv.symm_apply_apply] at he
  erw [he,map_smul,LinearEquiv.apply_symm_apply]
  rfl

end GI.Vector.Coordinates.Decompose.Units
