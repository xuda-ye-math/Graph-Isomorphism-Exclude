module

public import Isomorphism.Quartic.Affine.Digit.Interface

@[expose] public section

/-!
# The witnesses selected by the ordered inspection

Both searches use the supplied order. The first tests generators
on the full vector, and the second compares the transported row of
the source with its row at the destination.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Vector.Affine

variable {i : ℕ}

namespace Case

variable (z : Case i)

def bad (g : z.M.G) : Bool :=
  let _ := z.M.coords.decEq
  decide (z.M.action.act g z.v ≠ z.v)

def defect (g : z.M.G) (j : z.r.Row) : Bool :=
  let _ := z.r.child.coords.decEq
  decide (z.r.child.action.act (z.r.route j g) (z.r.row z.v j) ≠ z.r.row z.v (z.r.outer.act j g))

theorem bad_iff (g : z.M.G) : z.bad g = true ↔ z.M.action.act g z.v ≠ z.v := by
  simp [bad]

theorem defect_iff (g : z.M.G) (j : z.r.Row) :
    z.defect g j = true ↔
      z.r.row (z.M.action.act g z.v) (z.r.outer.act j g) ≠ z.r.row z.v (z.r.outer.act j g) := by
  rw [z.r.row_act]
  simp [defect]

def moving : Bool :=
  match z.T.inspect z.hs with
  | .fixed _ => false
  | .moved _ => true

theorem moving_eq :
    z.moving = true ↔ ¬ ∀ g ∈ z.T.gens, z.M.action.act g z.v = z.v := by
  unfold moving
  generalize e : z.T.inspect z.hs = choice
  unfold Frame.Restriction.Problem.inspect at e
  dsimp only at e
  split at e
  · subst choice
    exact iff_of_false Bool.false_ne_true (not_not.mpr ‹_›)
  · subst choice
    exact iff_of_true rfl ‹_›

theorem fixed (h : z.moving = false) : ∀ g ∈ z.T.S, z.M.action.act g z.v = z.v := by
  cases e : z.T.inspect z.hs with
  | fixed he => exact he
  | moved w => simp [moving,e] at h

theorem moved (h : z.moving = true) : ∃ w, z.T.inspect z.hs = .moved w := by
  cases e : z.T.inspect z.hs with
  | fixed he => simp [moving,e] at h
  | moved w => exact ⟨w,rfl⟩

end Case

structure Witness (i : ℕ) extends Case i where
  w : T.Violation
  selected : T.inspect hs = .moved w

namespace Witness

variable (z : Witness i)

theorem selectors :
    z.T.gens.find? z.toCase.bad = some z.w.g.val ∧
    (List.finRange z.r.reps.length).find? (z.toCase.defect z.w.g.val) = some z.w.i := by
  have h := z.selected
  unfold Frame.Restriction.Problem.inspect at h
  dsimp only at h
  split at h
  · contradiction
  have e := Frame.Restriction.Problem.Inspection.moved.inj h
  rw [← e]
  exact ⟨(Option.some_get _).symm,(Option.some_get _).symm⟩

end Witness

end GI.RAM.First.Quartic.Inflation.Affine.Digit
