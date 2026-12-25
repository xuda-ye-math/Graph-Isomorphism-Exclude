module

public import GITheory.Group.Height.Outer.PSL.Field.Root
public import GITheory.Group.LinearRoot.Elements

@[expose] public section

/-!
# Root preservation from the first row and column

Commutators recover the remaining root groups with their coefficient
products. In particular, the star data only need to cover nonzero inputs.
-/

namespace GI.Height.OuterBudget.Projective

open scoped MatrixGroups commutatorElement

variable {n : ℕ} {F : Type*} [Field F] {i j k : Fin (n+3)}

theorem root_commutator (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : F) :
    ⁅root hik a, root hkj b⁆ = root hij (a*b) := by
  unfold root
  rw [← map_commutatorElement,commutatorElement_def,
    LinearRoot.elementary_relation hik hkj hij,mul_assoc,← mul_inv_rev,mul_inv_cancel_right]

theorem preserves_of_star (e : MulAut PSL(n+3,F))
    (h : ∀ i : Fin (n+2), ∀ a : Fˣ, ∃ c d : F,
      e (root (Fin.succ_ne_zero i) (a : F)) = root (Fin.succ_ne_zero i) c ∧
      e (root (Fin.succ_ne_zero i).symm (a : F)) = root (Fin.succ_ne_zero i).symm d) :
    Preserves e := by
  have hs (i : Fin (n+2)) (a : F) : ∃ c d : F,
      e (root (Fin.succ_ne_zero i) a) = root (Fin.succ_ne_zero i) c ∧
      e (root (Fin.succ_ne_zero i).symm a) = root (Fin.succ_ne_zero i).symm d := by
    by_cases ha : a = 0
    · exact ⟨0,0,by simp [ha]⟩
    exact h i (Units.mk0 a ha)
  intro i j hij a
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (hij rfl)
  · rename_i j
    obtain ⟨_,d,_,hd⟩ := hs j a
    exact ⟨d,hd⟩
  · rename_i i
    obtain ⟨c,_,hc,_⟩ := hs i a
    exact ⟨c,hc⟩
  · rename_i i j
    obtain ⟨c,_,hc,_⟩ := hs i a
    obtain ⟨_,d,_,hd⟩ := hs j 1
    refine ⟨c*d,?_⟩
    have hr := root_commutator (Fin.succ_ne_zero i) (Fin.succ_ne_zero j).symm hij a 1
    rw [mul_one] at hr
    rw [← hr,map_commutatorElement,hc,hd,root_commutator _ _ hij]

end GI.Height.OuterBudget.Projective
