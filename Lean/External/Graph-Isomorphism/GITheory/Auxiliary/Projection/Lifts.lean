module

public import GITheory.Auxiliary.Projection.Question
public import GITheory.Group.Maps

@[expose] public section

/-!
# Generators of the algebra at one side of a projection round

Keep one corrected lift for each permutation generator. The algebra
also needs the full subspace of preserving coefficients, including
the nonunits. No generators for a unit group are required.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

variable (A : Side F G V) (U : Submodule F V)

def kernel := A.coeff ⊓ preserve U

def label : A.Pair →* G := MonoidHom.fst _ _

variable [Finite (RowEnd F V)]

structure Lifts where
  pairs : List A.Pair
  valid : ∀ t ∈ pairs, t ∈ A.allowed U
  full : listGroup (pairs.map A.label) = ⊤

def inside (D : Subalgebra F (RowEnd F V)) : Subgroup A.Pair where
  carrier := {p | (A.matrix p).val ∈ D}
  one_mem' := by rw [Set.mem_ofPred_eq,map_one,Units.val_one]; exact D.one_mem
  mul_mem' := by
    intro p q hp hq
    rw [Set.mem_ofPred_eq,map_mul,Units.val_mul]
    exact D.mul_mem hp hq
  inv_mem' := by
    intro p hp
    rw [Set.mem_ofPred_eq,map_inv]
    exact inverse_mem D hp

variable {A U}

namespace Lifts

variable (l : A.Lifts U)

theorem le : listGroup l.pairs ≤ A.allowed U :=
  (Subgroup.closure_le _).mpr (fun t ht => l.valid t ht)

theorem image : (listGroup l.pairs).map A.label = ⊤ := by
  rw [← listGroup_map,l.full]

include l in
theorem surjective (g : G) : ∃ u : A.coeffˣ, (g,u) ∈ A.allowed U := by
  have hm : g ∈ (listGroup l.pairs).map A.label := l.image.symm ▸ Subgroup.mem_top g
  obtain ⟨⟨k,u⟩,h,rfl⟩ := hm
  exact ⟨u,l.le h⟩

theorem generate :
    listGroup l.pairs ⊔ (A.allowed U ⊓ A.label.ker) = A.allowed U := by
  apply generated_by_image_kernel _ l.le
  exact le_antisymm (Subgroup.map_mono l.le) (by rw [l.image]; exact le_top)

def matrices : List (RowEnd F V) := l.pairs.map fun t => (A.matrix t).val

def atoms : Set (RowEnd F V) := (A.kernel U : Set _) ∪ {a | a ∈ l.matrices}

theorem contained : l.atoms ⊆ generated A.operators U := by
  rintro a (ha|ha)
  · exact mem_generated (A.coeff_mem ha.1) ha.2
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact mem_generated (A.mat_mem t) (l.valid t ht)

end Lifts
end Side

end GI.Auxiliary.Projection
