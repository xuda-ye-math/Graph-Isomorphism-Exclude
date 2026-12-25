module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Product
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Blocks

@[expose] public section

/-!
# The complementary projector as a product over the line slots

The indexed tensor product retains the identity on each moving
factor. Thus the only operators that have to be multiplied are the
ones in the supplied list of nonmoving factors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

open Join Join.Quartic Effective

variable {K G U X J : Type} [Field K] [Group G] [AddCommGroup U] [Module K U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X}
    (S : System ρ (Join.extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    (a : Label S L)
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite K U] [Nontrivial U] [∀ i, Module.Finite K (V i)]

theorem block (t : List J) (ht : Listing t) :
    (t.map (fun j => onFourth (S.f (.inr j))
      (Units.matrix (L j).b (a (.inr j)) (a (.inr j))))).prod =
      (sections S L).block a := by
  have h : ∀ i, i ∉ t.map Sum.inr → retained S L a i = 1 := by
    rintro (x|j) hi
    · rfl
    · exact (hi (List.mem_map.mpr ⟨j,ht.full j,rfl⟩)).elim
  have eq := ordered S (retained S L a) (t.map Sum.inr) (ht.nodup.map Sum.inr_injective) h
  rw [product,List.map_map] at eq
  apply (LinearEquiv.conjAlgEquiv K (order S)).injective
  refine eq.trans ?_
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := (order S).surjective w
  change _ = order S ((sections S L).block a ((order S).symm (order S z)))
  rw [LinearEquiv.symm_apply_apply]
  exact (sections_eq S L a z).symm

end GI.Vector.Coordinates.Decompose.Diagonal

