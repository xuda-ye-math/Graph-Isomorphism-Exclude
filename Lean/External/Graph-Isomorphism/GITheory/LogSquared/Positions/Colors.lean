module

public import GITheory.LogSquared.Positions.Cells

@[expose] public section

/-!
# A classification-free two-subset test for a perfect simple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Colors
variable {H X T : Type} [Group H] [Group T] (σ : RightAction H X)

variable [IsSimpleGroup T] [Group.IsPerfect T] (p : H →* T)

/-- If every pair of subsets preserves the full image, so does fixing any
finite list of points individually. At each step the old pointwise
stabilizer is normal in the setwise stabilizer of the old set. -/
theorem pointwise (hp : Function.Surjective p)
    (hall : ∀ a b : Set X, (setwise σ a ⊓ setwise σ b).map p = ⊤)
    (s : Finset X) : (σ.atPoints s).map p = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [RightAction.atPoints]
    simpa using Subgroup.map_top_of_surjective p hp
  | @insert x s _ ih =>
    rw [σ.atPoints_insert]
    apply σ.keep_image p x (normalizes σ s) ih
    intro y
    obtain ⟨a,b,h⟩ := encode σ s x y
    exact top_unique ((hall a b).symm.le.trans (Subgroup.map_mono h))

theorem two_subsets [Finite X] (hp : Function.Surjective p)
    (hk : σ.toPerm.ker ≤ p.ker) :
    ∃ a b : Set X, ∃ t : T, ∀ g ∈ setwise σ a ⊓ setwise σ b, p g ≠ t := by
  classical
  let _ := Fintype.ofFinite X
  by_contra! h
  have e := pointwise σ p hp (fun a b => top_unique fun t _ => h a b t) Finset.univ
  have hle : σ.atPoints Finset.univ ≤ p.ker := by
    intro g hg
    exact hk ((σ.ker_iff_fixed g).mpr fun x => (σ.mem_atPoints _ _).mp hg x (Finset.mem_univ x))
  exact top_ne_bot (e.symm.trans ((Subgroup.map_eq_bot_iff _).mpr hle))

end Colors

end GI.LogSquared.Positions
end

