module

public import GIReduce.LogSquared.Coordinates.Input

@[expose] public section

/-! # Physical row order without the old chart size restriction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.Faithful GI.Tables

namespace Ordered
variable {G : Type} [Group G] {m : ℕ} (T : GI.Tables.Input G) (e : Fin m ≃ Fin T.rows)

def action : RightAction G (Fin m) where
  act i g := e.symm (T.action.act (e i) g)
  act_one i := by rw [T.action.act_one,e.symm_apply_apply]
  act_mul i g h := by rw [e.apply_symm_apply,T.action.act_mul]

theorem act (i : Fin m) (g : G) :
    e ((action T e).act i g) = T.action.act (e i) g :=
  e.apply_symm_apply _

def input : GI.Tables.Input G where
  rows := m
  action := action T e
  cell i j := T.cell (e i) (e j)
  compatible := by
    constructor
    · intro i j g hg
      exact e.injective ((act T e i g).trans (T.compatible.moves hg))
    intro i i' j j' g h k hg hh hk
    exact T.compatible.ternary hg hh hk

theorem solutions : (input T e).solutions = T.solutions := by
  ext g
  change (∀ i, g ∈ entries T.cell (e i) (e ((action T e).act i g))) ↔
    ∀ i, g ∈ entries T.cell i (T.action.act i g)
  simp only [act]
  constructor
  · intro h i
    obtain ⟨a,rfl⟩ := e.surjective i
    exact h a
  exact fun h i => h (e i)

theorem good (n : ℕ) (a : Answer G) : (input T e).Good n a ↔ T.Good n a := by
  rw [Input.Good,Input.Good,solutions]

end Ordered

end GI.LogSquared.Coordinates.Native
end
