module

public import GIReduce.LogSquared.Positions.TreeTerminal

@[expose] public section

/-!
# Endpoint ranks return the full generator group without a label scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Stack
variable {F S V : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    {n k : ℕ} (b : Basis (Fin n) F V) (ρ : ProjectiveRight F S V)

include b in
theorem extreme (x y : Rows F V k) (hx : Function.Injective x) (hy : Function.Injective y)
    (he : k = 0 ∨ k = n) :
    mixedSet (action (Fin k → F) ρ) (End F (Fin k → F)) x y = Set.univ := by
  rw [exact_set ρ x y hx hy]
  apply Set.eq_univ_of_forall
  intro g
  change x.range.map (ρ.act g).toLinearMap = y.range
  rcases he with rfl|rfl
  · have hz (f : Rows F V 0) : f.range = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      exact LinearMap.ext (fun v => (congrArg f (Subsingleton.elim v 0)).trans (map_zero _))
    rw [hz,hz,Submodule.map_bot]
  · let _ := Module.Finite.of_basis b
    have hd : finrank F (Fin k → F) = finrank F V := by
      rw [Module.finrank_pi,finrank_eq_card_basis b]
    have ht (f : Rows F V k) (hf : Function.Injective f) : f.range = ⊤ :=
      LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf)
    rw [ht x hx,ht y hy,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (ρ.act g).surjective

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq S]
    (D : GI.Service.Domain S X) (s : List S)

def whole (hs : listGroup s = ⊤) : Reply (Set.univ : Set S) := by
  let _ : Finite S := Finite.of_injective _ D.faithful
  let q : Option (GeneratorCoset S) := some ⟨s,1⟩
  refine ⟨BudgetTest.shorten D.member q,(BudgetTest.shorten_exact _ D.member_iff q).trans ?_,
    BudgetTest.shorten_limit _ D.member_iff q⟩
  change RightSet (listGroup s) 1 = Set.univ
  rw [hs]
  exact Set.eq_univ_of_forall (fun _ => Subgroup.mem_top _)

end Stack

end Mixed
end GI.LogSquared.Positions
end

