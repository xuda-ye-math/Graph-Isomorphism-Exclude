module

public import GIReduce.LogSquared.Positions.TreeAlignment

@[expose] public section

/-!
# Merging all successful alignment representatives without a group scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (U W : Submodule F V)

variable (K : Subgroup S) (gs rs : List S) (test : S → Bool)
    (hk : K ≤ R.batchGroup ⊤ U)
    (hg : listGroup gs = K) (hr : Covers K rs)
    (ht : ∀ g, test g ↔ R.aligns U W g)

def pieces := (rs.filter test).map fun g => (⟨gs,g⟩ : GeneratorCoset S)

include hk hg hr ht in
theorem pieces_exact : (⋃ z ∈ pieces gs rs test, z.solutions) = fiber R U W := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg'⟩
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hz
    have hh : t ∈ fiber R U W := (ht t).mp (List.mem_filter.mp hm).2
    rw [fiber_coset R U W hh,mem_rightSet]
    exact hk (hg ▸ (show g*t⁻¹ ∈ listGroup gs from hg'))
  · intro h
    obtain ⟨t,htr,hg'⟩ := hr g
    have hh : t ∈ fiber R U W := by
      rw [fiber_coset R U W h,mem_rightSet]
      simpa using (R.batchGroup ⊤ U).inv_mem (hk hg')
    exact ⟨⟨gs,t⟩,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨htr,(ht t).mpr hh⟩,rfl⟩,
      (show g*t⁻¹ ∈ listGroup gs by rwa [hg])⟩

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq S] (P : GI.Service.Domain S X)

include hk hg hr ht in
def merge : Stack.Reply (fiber R U W) := by
  let _ : Finite S := Finite.of_injective _ P.faithful
  let L := pieces gs rs test
  let z := GeneratorCoset.mergeSuccesses L
  have he := pieces_exact R U W K gs rs test hk hg hr ht
  have hc : TernaryClosed (⋃ c ∈ L, c.solutions) := he.symm ▸ fiber_closed R U W
  exact ⟨BudgetTest.shorten P.member z,(BudgetTest.shorten_exact _ P.member_iff _).trans
    ((GeneratorCoset.mergeSuccesses_correct L hc).trans he),
    BudgetTest.shorten_limit _ P.member_iff _⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

