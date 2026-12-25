module

public import GITheory.Vector.Affine.Principal.Weight
public import GIReduce.Vector.Affine.Principal.Rows
public import GIReduce.Vector.Affine.Principal.SmallImage

@[expose] public section

/-!
# Composable restrictions of simple modules

Each child is a generated permutation subgroup together with a surjective
linear projection to a simple module. The root kernel stays inside every
subgroup. This invariant is needed by the final cyclic comparison.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

theorem commutant_field (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    IsField (N.action.intertwiners ⊤) := by
  rw [← N.action.commutant_eq N.opBasis]
  exact N.endomorphism_field hs (N.dimension_pos_iff.mp hn)

structure Restriction (N : Frame.{0,0} p P d) where
  child : Frame.{0,0} p P d
  embed : child.G →* N.G
  faithful : Function.Injective embed
  compatible : ∀ g, child.π.toPerm g = N.π.toPerm (embed g)
  points : child.points = N.points
  short : child.gens.length ≤ max N.gens.length (Fintype.card P ^ 2)
  narrow : child.width ≤ N.width
  project : N.V →ₗ[ZMod p] child.V
  onto : Function.Surjective project
  equivariant : ∀ g v, project (N.action.act (embed g) v) = child.action.act g (project v)
  kernel : N.action.left.ker ≤ embed.range
  simple : child.action.Simple
  positive : 0 < child.dimension
  weight : embed.range.index * child.action.weight ≤ N.action.weight

namespace Restriction

variable (C : N.Restriction)

def refl (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    N.Restriction where
  child := N
  embed := MonoidHom.id _
  faithful := Function.injective_id
  compatible _ := rfl
  points := rfl
  short := le_max_left _ _
  narrow := le_rfl
  project := LinearMap.id
  onto := Function.surjective_id
  equivariant _ _ := rfl
  kernel _ _ := ⟨_,rfl⟩
  simple := hs
  positive := hn
  weight := by
    rw [Subgroup.index_eq_one.mpr (MonoidHom.range_eq_top.mpr Function.surjective_id),one_mul]

theorem kernel_inside (g : C.child.G) (hg : C.embed g ∈ N.action.left.ker) :
    g ∈ C.child.action.left.ker := by
  apply (C.child.action.left_eq_one _).mpr
  intro w
  obtain ⟨v,rfl⟩ := C.onto w
  rw [← C.equivariant,(N.action.left_eq_one _).mp hg]

theorem index_le : C.embed.range.index ≤ N.dimension := by
  have hp := C.child.action.weight_pos (C.child.commutant_field C.simple C.positive)
  rw [N.dimension_eq]
  exact (Nat.le_mul_of_pos_right _ hp).trans (C.weight.trans N.action.weight_le)

theorem weight_lt (ht : 2 ≤ C.embed.range.index) : C.child.action.weight < N.action.weight := by
  have hp := C.child.action.weight_pos (C.child.commutant_field C.simple C.positive)
  have h := (Nat.mul_le_mul_right _ ht).trans C.weight
  omega

def comp (D : C.child.Restriction) : N.Restriction where
  child := D.child
  embed := C.embed.comp D.embed
  faithful := C.faithful.comp D.faithful
  compatible g := (D.compatible g).trans (C.compatible _)
  points := D.points.trans C.points
  short := D.short.trans (max_le C.short (le_max_right _ _))
  narrow := D.narrow.trans C.narrow
  project := D.project.comp C.project
  onto := D.onto.comp C.onto
  equivariant g v := by
    rw [LinearMap.comp_apply,MonoidHom.comp_apply,C.equivariant,D.equivariant]
    rfl
  kernel := by
    intro g hg
    obtain ⟨x,rfl⟩ := C.kernel hg
    obtain ⟨y,rfl⟩ := D.kernel (C.kernel_inside x hg)
    exact ⟨y,rfl⟩
  simple := D.simple
  positive := D.positive
  weight := by
    rw [MonoidHom.range_comp,Subgroup.index_map_of_injective _ C.faithful,Nat.mul_comm D.embed.range.index,
      Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ D.weight).trans C.weight

end Restriction

structure StrictRestriction (N : Frame.{0,0} p P d) extends N.Restriction where
  strict : 2 ≤ embed.range.index

end GI.Vector.Affine.Frame
