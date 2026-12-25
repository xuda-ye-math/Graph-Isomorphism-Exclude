module

public import GITheory.LogSquared.Positions.Marks

@[expose] public section

/-!
# A frame with exactly one mark for each basis vector
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Marks
variable {I : Type} [Fintype I] {E V : I → Type}
    [∀ i, Field (E i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]

variable [∀ i, FiniteDimensional (E i) (V i)] (U : ∀ i, Submodule (E i) (V i))

def basisList : List (Σ i, V i) :=
  Finset.univ.toList.flatMap fun i =>
    (List.finRange (finrank (E i) (U i))).map fun j =>
      ⟨i,(Module.finBasis (E i) (U i) j).val⟩

theorem basis_length :
    (basisList U).length = ∑ i, finrank (E i) (U i) := by
  classical
  rw [basisList,List.length_flatMap,
    ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

theorem basis_space (i : I) : space E (basisList U) i = U i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (show Sigma.mk i x ∈ basisList U from hx)
    obtain ⟨k,_,he⟩ := List.mem_map.mp hj
    let S : (Σ i, V i) → Prop := fun y => y.2 ∈ U y.1
    exact show S ⟨i,x⟩ from he ▸ (show S _ from (Module.finBasis (E j) (U j) k).property)
  have h : (⊤ : Submodule (E i) (U i)) ≤ (space E (basisList U) i).comap (U i).subtype := by
    rw [← (Module.finBasis (E i) (U i)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply Submodule.subset_span
    exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨k,by simp,rfl⟩⟩
  exact fun x hx => h (show (⟨x,hx⟩ : U i) ∈ (⊤ : Submodule (E i) (U i)) from trivial)

end Marks

end GI.LogSquared.Positions
end

