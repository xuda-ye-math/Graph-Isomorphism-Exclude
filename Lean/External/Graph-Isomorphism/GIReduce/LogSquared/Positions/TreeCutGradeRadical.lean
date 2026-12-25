module

public import GIReduce.LogSquared.Positions.TreeCutGradeLabels

@[expose] public section

/-!
# The translation space is the intersection of the band with the radical of the aligned module
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)

theorem radical_point (v : M.W) :
    v ∈ radical A M.W ↔ ∃ a ∈ Ring.jacobson A, a • M.point = v := by
  rw [at_top M.killed M.aligned,M.cyclic]
  constructor
  · intro h
    refine Submodule.smul_induction_on h
      (p := fun w => ∃ a ∈ Ring.jacobson A, a • M.point = w) ?_ ?_
    · intro a ha b hb
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      exact ⟨a*c,Ideal.mul_mem_right _ _ ha,mul_smul _ _ _⟩
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,Ideal.add_mem _ ha hb,add_smul _ _ _⟩
  rintro ⟨a,ha,rfl⟩
  exact Submodule.smul_mem_smul ha (Submodule.mem_span_singleton_self _)

theorem translation_space (v : M.W) :
    v ∈ Blocks.Sections.cut M.band ↔
      ∃ a ∈ Ring.jacobson A, a • M.point ∈ M.band ∧ a • M.point = v := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := (radical_point M v).mp h.1
    exact ⟨a,ha,he.symm ▸ h.2,he⟩
  rintro ⟨a,ha,h,rfl⟩
  exact ⟨(radical_point M _).mpr ⟨a,ha,rfl⟩,h⟩

theorem radical_band {a : A} (ha : a ∈ Ring.jacobson A) (v : bandFibre M) :
    a • v.val = a • M.point := by
  have h : a • (v.val - M.point) ∈ Ring.jacobson A • M.band :=
    Submodule.smul_mem_smul ha v.property
  rw [M.killed,Submodule.mem_bot,smul_sub,sub_eq_zero] at h
  exact h

end Cut

end Mixed
end GI.LogSquared.Positions
end

