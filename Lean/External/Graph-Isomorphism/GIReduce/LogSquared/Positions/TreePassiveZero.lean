module

public import GIReduce.LogSquared.Positions.TreePassiveUnit

@[expose] public section

/-!
# Handle zero inputs before entering a recursive comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S I : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)

open GI.Tables.Subset

theorem zero_status {g : S} (hg : g ∈ mixedSet R.action C x y) : x = 0 ↔ y = 0 := by
  obtain ⟨u,hu⟩ := hg
  change R.move g u x = y at hu
  rw [← hu,map_eq_zero_iff _ (R.move g u).injective]

def mismatch (h : ¬ (x = 0 ↔ y = 0)) : Corrected R x y :=
  ⟨⟨none,(Set.eq_empty_of_forall_notMem (fun _ hg => h (zero_status R x y hg))).symm,
    by simp [BudgetTest.Short]⟩,1,by simp⟩

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq S] (D : Service.Domain S X)
    (s : List S) (hs : listGroup s = ⊤)

include hs in
def bothZero : Corrected R 0 0 := by
  let _ := Finite.of_injective _ D.faithful
  have he : mixedSet R.action C 0 0 = Set.univ := by
    exact Set.eq_univ_of_forall fun g => ⟨1,show R.move g 1 0 = 0 from map_zero _⟩
  exact ⟨⟨BudgetTest.shorten D.member (whole s),
    (BudgetTest.shorten_exact _ D.member_iff _).trans ((whole_correct hs).trans he.symm),
    BudgetTest.shorten_limit _ D.member_iff _⟩,1,fun _ _ => map_zero _⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

