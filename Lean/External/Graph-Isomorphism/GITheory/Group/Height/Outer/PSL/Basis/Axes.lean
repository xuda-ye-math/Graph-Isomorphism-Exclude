module

public import GITheory.Group.Height.Outer.PSL.Basis.Action

@[expose] public section

/-!
# A basis for two oriented stars

One vector from the common direction of the second family and
one vector from each index of the first family supply all axes.
The dual tests use the opposite families in reverse order.
-/

namespace GI.Height.OuterBudget.Star

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (X Y : Fin (n+2) × Fˣ → Ray F V)

def axis : Fin (n+3) → V :=
  Fin.cases (Y (0,1)).v (fun i => (X (i,1)).v)

def test : Fin (n+3) → Module.Dual F V :=
  Fin.cases (X (0,1)).f (fun i => (Y (i,1)).f)

variable {X Y}

namespace Oriented

theorem diagonal (h : Oriented X Y) (i j : Fin (n+3)) :
    test X Y i (axis X Y j) = 0 ↔ i ≠ j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact iff_of_false (h.xy _ _) (fun he => he rfl)
  · exact iff_of_true (h.xx _ _) (Ne.symm (Fin.succ_ne_zero _))
  · exact iff_of_true (h.yy _ _) (Fin.succ_ne_zero _)
  · rename_i k l
    simpa only [test,axis,Fin.cases_succ,ne_eq,Fin.succ_inj] using h.yx (k,1) (l,1)

theorem x_axis (h : Oriented X Y) (i : Fin (n+2)) (a : Fˣ) (k : Fin (n+3))
    (he : k ≠ i.succ) : test X Y k (X (i,a)).v = 0 := by
  cases k using Fin.cases
  · exact h.xx _ _
  · rename_i k
    exact (h.yx (k,1) (i,a)).mpr fun eq => he (congrArg Fin.succ eq)

theorem x_test (h : Oriented X Y) (i : Fin (n+2)) (a : Fˣ) (k : Fin (n+3))
    (he : k ≠ 0) : (X (i,a)).f (axis X Y k) = 0 := by
  cases k using Fin.cases
  · exact (he rfl).elim
  · exact h.xx _ _

theorem y_axis (h : Oriented X Y) (i : Fin (n+2)) (a : Fˣ) (k : Fin (n+3))
    (he : k ≠ 0) : test X Y k (Y (i,a)).v = 0 := by
  cases k using Fin.cases
  · exact (he rfl).elim
  · exact h.yy _ _

theorem y_test (h : Oriented X Y) (i : Fin (n+2)) (a : Fˣ) (k : Fin (n+3))
    (he : k ≠ i.succ) : (Y (i,a)).f (axis X Y k) = 0 := by
  cases k using Fin.cases
  · exact h.yy _ _
  · rename_i k
    exact (h.yx (i,a) (k,1)).mpr fun eq => he (congrArg Fin.succ eq.symm)

end Oriented
end GI.Height.OuterBudget.Star
