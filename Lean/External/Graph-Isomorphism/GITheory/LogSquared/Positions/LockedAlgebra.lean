module

public import GITheory.LogSquared.Positions.LockedOrbits
public import GITheory.Position.Batches.Perfect

@[expose] public section

/-!
# Row algebras at the actual span stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
namespace Entry
open Module GI.Position GI.Position.Batches
variable {F V C H I Q : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {D : Context F H V C} {M Y : Subgroup H} {U W : Submodule F V}
    [Fintype I] [Group Q] (E : D.Corrections M U) (A : Named M I) (f : M →* Q)
    (r : ℕ)

def inclusion (D : Context F H V C) (M : Subgroup H) (U : Submodule F V) :
    D.batchGroup M U →* M :=
  Subgroup.inclusion (show D.batchGroup M U ≤ M from inf_le_left)

def extra : Subalgebra F (RowEnd F U) :=
  ⨅ L, ⨅ _ : L ∈ rows (A.onGroup (inclusion D M U)) (f.comp (inclusion D M U)) r,
    E.testAlgebra L

omit [Fintype I] in
theorem induced_le : induced C U ≤ extra E A f r :=
  le_iInf₂ fun L _ => E.induced_le L

omit [Fintype I] in
theorem test_le (L : Subgroup (D.batchGroup M U))
    (h : L ∈ rows (A.onGroup (inclusion D M U)) (f.comp (inclusion D M U)) r) :
    extra E A f r ≤ E.testAlgebra L := iInf₂_le L h

omit [Fintype I] in
theorem central (hc : D.Commutes Y M) : extra E A f r ≤ D.central Y U := by
  let B := A.onGroup (inclusion D M U)
  let x : B.Frame := ([],[])
  let L := locked B (f.comp (inclusion D M U)) x
  exact (test_le E A f r L ⟨x,Nat.zero_le _,none,rfl⟩).trans (E.test_central Y L hc)

variable [Finite M] [Finite F] [FiniteDimensional F U] (hj : JointFaithful A f)
include hj in
theorem separates (K : Subgroup (D.batchGroup M U)) [Group.IsPerfect K]
    (hk : (A.onGroup (inclusion D M U)).movement K ≤ 4*r)
    (h : ∀ k ∈ K, (E.lift k).val ∈ extra E A f r) :
    ∀ k ∈ K, ∃ a : (induced C U)ˣ, (E.lift k).val = ((a : induced C U) : RowEnd F U) := by
  let : Finite (D.batchGroup M U) := Finite.of_injective _
    (Subgroup.inclusion_injective (show D.batchGroup M U ≤ M from inf_le_left))
  let : Finite (End F U) := Module.finite_of_finite F
  let : Finite (RowEnd F U) := Finite.of_injective _ MulOpposite.unop_injective
  have he : JointFaithful (A.onGroup (inclusion D M U)) (f.comp (inclusion D M U)) := by
    intro g hg hv
    exact Subtype.ext (congrArg (fun x : M => x.val) (hj _ hg hv))
  refine locked_separation _ _ K hk he E.unitSection ?_
  intro x hx i k hK
  exact test_le E A f r _ ⟨x,hx,i,rfl⟩ (h k hK)

end Entry
end Mixed

end GI.LogSquared.Positions
end

