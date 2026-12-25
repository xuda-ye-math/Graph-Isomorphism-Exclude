module

public import GITheory.LogSquared.Positions.Band

@[expose] public section

/-!
# Single-position vectors span the induced space and stay on one position
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra GI.Position GI.Position.WreathAction Module
variable {G U X : Type} [Group G] [Group U] {f : G →* Wreath U X}
namespace Band
variable (B : Band f)
variable [DecidableEq X]

def pure : Set B.space :=
  Set.range fun p : B.cells × B.V => Pi.single p.1 p.2

theorem small {u w : ℕ} (hx : B.cells.card ≤ u) (hv : Nat.card B.V ≤ 2^w)
    (hw : w ≤ Nat.clog 2 (u+2)) : Nat.card B.pure ≤ 2^level u := by
  let j := fun p : B.cells × B.V => (Pi.single p.1 p.2 : B.space)
  refine (Nat.card_le_card_of_surjective (Set.rangeFactorization j) Set.rangeFactorization_surjective).trans ?_
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥B.cells),Fintype.card_coe]
  exact (Nat.mul_le_mul_left _ hv).trans (inputs hx hw).1

theorem total : Submodule.span B.E B.pure = ⊤ := by
  apply top_unique
  intro v _
  have he : v = ∑ x : B.cells, Pi.single x (v x) := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · rw [Pi.single_eq_same]
    · intro x _ hn
      exact Pi.single_eq_of_ne hn.symm _
    simp
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨⟨x,v x⟩,rfl⟩

theorem stable (g : G) : ∀ v ∈ B.pure, B.action.act g v ∈ B.pure := by
  rintro _ ⟨⟨x,v⟩,rfl⟩
  let y := B.shift g⁻¹ x
  have he : B.shift g y = x := Subtype.ext (by simp [y,shift])
  refine ⟨⟨y,B.localAction.act ((f g).base x.val) v⟩,?_⟩
  funext z
  rw [B.apply]
  by_cases hz : z = y
  · subst z
    simp [he]
  have hx : B.shift g z ≠ x := fun h => hz (B.shift_inj g (h.trans he.symm))
  simp [Pi.single_eq_of_ne hz,Pi.single_eq_of_ne hx]

end Band
end Mixed

end GI.LogSquared.Positions
end

