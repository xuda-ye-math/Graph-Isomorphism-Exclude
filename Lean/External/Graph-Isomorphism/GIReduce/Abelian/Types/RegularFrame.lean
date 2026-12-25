module

public import GIReduce.Abelian.Types.Frame
public import GITheory.Abelian.Types.RegularChild
public import GIReduce.Algebra.Finite.Scalar.Operators

@[expose] public section

/-!
# Executable homogeneous probe for the denominator

Use the old kernel generators and multiply their matrices on the
left. The algebra is generated from the identity by row operations.
The choice of a simple model is used only to certify the bounds.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable (a : Labels N s)

theorem regular_bounded : GammaHat d (Regular.lifted (component a)).left.range := by
  let τ := N.action.left.comp (listGroup s).subtype
  have hτ : τ.range ≤ N.action.left.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  apply bounded_image τ _ (GammaHat.of_injective (Subgroup.inclusion hτ)
    (Subgroup.inclusion_injective _) N.bounded)
  intro g hg
  apply ((Regular.lifted (component a)).left_eq_one g).mpr
  intro T
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((N.action.left_eq_one g.val).mp hg (T.val x).val)

def regularFrame : Frame.{0,0} p P d where
  G := listGroup s
  V := (component a).operators
  finite := Regular.finite_operators _
  π := N.π.comap (listGroup s).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := asMembers (listGroup s) s rfl
  generated := asMembers_generated _ _ _
  action := Regular.lifted (component a)
  coords := (component a).opCoordinates (asMembers (listGroup s) s rfl) (N.partCoords a)
    (asMembers_generated _ _ _)
  bounded := regular_bounded N s a

theorem regular_width : (regularFrame N s a).width ≤ N.width^2+1 := by
  have ht := (component a).opCoordinates_length (asMembers (listGroup s) s rfl)
    (N.partCoords a) (asMembers_generated _ _ _)
  have h : (N.partCoords a).gens.length * (N.partCoords a).tests.length ≤ N.width^2 := by
    simp only [partCoords,List.length_map,sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  exact max_le (ht.1.trans (Nat.add_le_add_right h _))
    (ht.2.le.trans (h.trans (Nat.le_succ _)))

theorem regular_length : (regularFrame N s a).gens.length = s.length := by
  change (asMembers (listGroup s) s rfl).length = _
  rw [asMembers,List.length_map,List.length_attach]

theorem regular_dimension [(listGroup s).Normal] (hs : N.action.Simple) :
    (regularFrame N s a).dimension ≤ degree a ^ 2 := by
  rw [Frame.dimension_eq]
  exact (Regular.principal a (semisimple_normal hs _)).2.1

theorem regular_exact :
    {g | (regularFrame N s a).action.act g (1 : (component a).operators) = (1 : (component a).operators)} =
      ((component a).left.ker : Set (listGroup s)) :=
  Regular.lifted_exact (component a)

end GI.Vector.Affine.Frame.Types
