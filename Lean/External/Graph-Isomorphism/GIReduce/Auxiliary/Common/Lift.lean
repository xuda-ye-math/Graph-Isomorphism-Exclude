module

public import GIReduce.Auxiliary.Common.Restore

@[expose] public section

/-!
# Evaluating the stored physical lifts in the common algebra

All lifting was done in the projection phase. At the initial history
we only restrict known units and evaluate them. The two input lists
are neither enlarged nor reordered.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

namespace Supports

variable {R A} (s : R.Supports A)
variable [Finite (RowEnd F V)] {U : Submodule F V} (hu : R.read.range = U)

include s hu in
theorem in_D {t : A.Pair} (ht : t ∈ A.allowed U) : (A.matrix t).val ∈ R.D := by
  rw [← s.generate,hu]
  exact mem_generated (A.mat_mem t) ht

def imageUnit (t : A.Pair) (ht : t ∈ A.allowed U) : Mˣ :=
  Units.map R.right.toMonoidHom (restrictUnit R.D (A.matrix t) (s.in_D hu ht))

theorem imageUnit_label (t : A.Pair) (ht : t ∈ A.allowed U) :
    R.Label A t.1 (s.imageUnit hu t ht) :=
  ⟨t.2,(R.at_x ⟨_,s.in_D hu ht⟩).symm⟩

variable (l : A.Lifts U)

def imagePairs : List (G × Mˣ) :=
  l.pairs.attach.map fun t => (t.val.1,s.imageUnit hu t.val (l.valid _ t.property))

theorem imagePairs_order : (s.imagePairs hu l).map Prod.fst = l.pairs.map A.label := by
  rw [imagePairs,List.map_map]
  change l.pairs.attach.map (fun i => A.label i.val) = _
  rw [List.attach_map_val]

variable [Finite M]

def start : s.Lifts ⊤ where
  pairs := s.imagePairs hu l
  valid := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨s.imageUnit_label hu t.val (l.valid _ t.property),Algebra.mem_top⟩
  full := by
    change listGroup ((s.imagePairs hu l).map Prod.fst) = ⊤
    rw [s.imagePairs_order,l.full]

end Supports

end Regular

end GI.Auxiliary.Common
