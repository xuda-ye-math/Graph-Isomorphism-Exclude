module

public import GITheory.Group.Height.Outer.PSL.Basis.Family

@[expose] public section

/-!
# Orientation of the opposite families

The nonzero evaluations at opposite indices choose an orientation.
The other mixed evaluations are then exactly a diagonal pairing.
-/

namespace GI.Height.OuterBudget.Star

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    {X Y : ι × Fˣ → Ray F V}

structure Oriented (X Y : ι × Fˣ → Ray F V) : Prop where
  xx : ∀ i j, (X i).f (X j).v = 0
  yy : ∀ i j, (Y i).f (Y j).v = 0
  xy : ∀ i j, (X i).f (Y j).v ≠ 0
  yx : ∀ i j, (Y i).f (X j).v = 0 ↔ i.1 ≠ j.1

namespace Configuration

theorem swap (h : Configuration X Y) : Configuration Y X where
  xx := h.yy
  yy := h.xx
  opposite i j e := (h.opposite j i e.symm).symm
  cross i j e := (h.cross j i (Ne.symm e)).elim (fun p => Or.inr p.symm)
    (fun p => Or.inl p.symm)

theorem oriented_of_nonzero (h : Configuration X Y)
    (hn : ∀ i j, (X i).f (Y j).v ≠ 0) : Oriented X Y where
  xx := family_zero (family h.xx)
  yy := family_zero (family h.yy)
  xy := hn
  yx i j := by
    refine ⟨fun he e => (h.opposite j i e.symm).2 he, fun hne => ?_⟩
    exact ((h.cross j i (Ne.symm hne)).resolve_right fun p => hn j i p.1).2

theorem oriented (h : Configuration X Y) : Oriented X Y ∨ Oriented Y X := by
  rcases family h.xx with hv|hf
  · right
    apply h.swap.oriented_of_nonzero
    intro i j h0
    exact (h.opposite i i rfl).2 (zero_on_direction (hv i j) h0)
  left
  apply h.oriented_of_nonzero
  intro i j h0
  exact (h.opposite j j rfl).1 (zero_on_form (hf j i) h0)

end Configuration
end GI.Height.OuterBudget.Star
