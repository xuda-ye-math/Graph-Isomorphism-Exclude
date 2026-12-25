module

public import GIReduce.LogSquared.Positions.TreeResidualGap

@[expose] public section

/-!
# Adjoin the entire normal factor to a reply from a supplement
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G : Type} [Group G] (K J : Subgroup G) [K.Normal] (k : List G)
    (hk : listGroup k = K)

def adjoin (a : Option (GeneratorCoset J)) : Option (GeneratorCoset G) :=
  a.map fun c => ⟨k ++ c.generators.map J.subtype,c.rep.val⟩

include hk in
theorem adjoin_exact (a : Option (GeneratorCoset J)) :
    answers (adjoin J k a) = {g | ∃ z ∈ K, ∃ j ∈ answers a, z * j.val = g} := by
  ext g
  cases a with
  | none =>
    change g ∈ (∅ : Set G) ↔ ∃ z ∈ K, ∃ j ∈ (∅ : Set J), z * j.val = g
    simp
  | some c =>
    change g * c.rep.val⁻¹ ∈ listGroup (k ++ c.generators.map J.subtype) ↔
      ∃ z ∈ K, ∃ j : J, j * c.rep⁻¹ ∈ listGroup c.generators ∧ z * j.val = g
    rw [listGroup_append,hk,listGroup_map,Subgroup.mem_sup_of_normal_left]
    constructor
    · rintro ⟨z,hz,_,⟨u,hu,rfl⟩,he⟩
      refine ⟨z,hz,u*c.rep,by rwa [mul_inv_cancel_right],?_⟩
      change z * (u.val * c.rep.val) = g
      rw [← mul_assoc,show z * u.val = g * c.rep.val⁻¹ from he,inv_mul_cancel_right]
    · rintro ⟨z,hz,j,hj,rfl⟩
      exact ⟨z,hz,_,Subgroup.mem_map_of_mem J.subtype hj,(mul_assoc _ _ _).symm⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

