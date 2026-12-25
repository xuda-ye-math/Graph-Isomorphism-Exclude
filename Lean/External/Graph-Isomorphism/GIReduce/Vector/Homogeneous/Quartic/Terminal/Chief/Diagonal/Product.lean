module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Slot
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units

@[expose] public section

/-!
# The ordered product of fourth-power actions

The partial product already has the required local action at every
visited index. In particular the list need only contain the positions
whose prescribed endomorphism differs from the identity.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

variable {K G U X : Type} [Field K] [Group G] [AddCommGroup U] [Module K U]
    [Fintype X] [DecidableEq X] {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X} (S : System ρ π V)
    [FiniteDimensional K U] [Nontrivial U] [∀ i, FiniteDimensional K (V i)]

abbrev order : Space K U ≃ₗ[K] ⨂[K] i, Space K (V i) :=
  (fourth K (Units.tensorIso S)).trans (grouped K V)

theorem realize (i : X) (a : End K (V i)) (x : U) :
    Units.tensorIso S (S.f i a x) = slot K V i a (Units.tensorIso S x) := by
  have t : LinearEquiv.conjAlgEquiv K (Units.tensorIso S) (S.f i a) = slot K V i a :=
    S.realization.choose_spec.1 i a
  have h := LinearMap.congr_fun t (Units.tensorIso S x)
  change Units.tensorIso S (S.f i a ((Units.tensorIso S).symm (Units.tensorIso S x))) = _ at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem position (i : X) (a : End K (Space K (V i))) :
    LinearEquiv.conjAlgEquiv K (order S) (onFourth (S.f i) a) =
      slot K (fun j => Space K (V j)) i a := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := (order S).surjective w
  change order S (onFourth (S.f i) a ((order S).symm (order S z))) = _
  rw [LinearEquiv.symm_apply_apply]
  have h := fourth_transport (S.f i) (slot K V i) (Units.tensorIso S) (realize S i) a z
  exact (congrArg (grouped K V) h).trans (fourth_slot K V i a _)

variable (a : ∀ i, End K (Space K (V i)))

abbrev product (xs : List X) := (xs.map fun i => onFourth (S.f i) (a i)).prod

theorem partial_product (xs : List X) (hn : xs.Nodup) :
    LinearEquiv.conjAlgEquiv K (order S) (product S a xs) =
      PiTensorProduct.map (fun i => if i ∈ xs then a i else 1) := by
  induction xs with
  | nil =>
    simp only [product,List.map_nil,List.prod_nil,map_one,List.not_mem_nil,ite_false]
    exact PiTensorProduct.map_one.symm
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have he : product S a (i :: xs) = onFourth (S.f i) (a i) * product S a xs := by
      rw [product,List.map_cons,List.prod_cons]
    rw [he,map_mul,position,ih ht]
    change PiTensorProduct.map
      (Function.update (fun j => (1 : End K (Space K (V j)))) i (a i)) *
      PiTensorProduct.map _ = _
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,hi,ite_false,List.mem_cons_self,ite_true,mul_one]
    simp only [Function.update_of_ne hj,one_mul,List.mem_cons,hj,false_or]

theorem ordered (xs : List X) (hn : xs.Nodup) (h : ∀ i, i ∉ xs → a i = 1) :
    LinearEquiv.conjAlgEquiv K (order S) (product S a xs) = PiTensorProduct.map a := by
  rw [partial_product S a xs hn]
  congr 1
  funext i
  split
  · rfl
  · exact (h i ‹_›).symm

end GI.Vector.Coordinates.Decompose.Diagonal

