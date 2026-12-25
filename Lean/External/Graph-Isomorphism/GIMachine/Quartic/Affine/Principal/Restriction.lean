module

public import GIMachine.Quartic.Affine.Descent.View
public import GIReduce.Vector.Affine.Principal.Chain

@[expose] public section

/-!
# Numbering and bounds along a restriction chain

Restriction preserves the point order and the unary size parameter.
The composed projection and inclusion agree definitionally with
iterating the original maps.
-/

namespace GI

open Vector.Affine Faithful

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

namespace RAM.First.Quartic.Inflation.Affine.Descent.View

def child {u : M.G →* Perm m} (v : View M u) (r : M.Restriction) :
    View r.child (u.comp r.embed) where
  e := v.e
  points := by rw [r.points]; exact v.points
  action g y := by rw [r.compatible]; exact v.action _ _

end RAM.First.Quartic.Inflation.Affine.Descent.View

namespace Vector.Affine.Frame

theorem Envelope.restrict {i N : ℕ} (h : M.Envelope i N) (r : M.Restriction) :
    r.child.Envelope i N := by
  refine ⟨h.large,h.characteristic,?_,h.degree,r.narrow.trans h.width,?_,?_⟩
  · exact (Nat.card_le_card_of_surjective r.project r.onto).trans h.card
  · rw [r.points]
    exact h.points
  · exact r.short.trans (max_le h.gens
      ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm))

namespace Restriction

variable (r : M.Restriction)

theorem comp_refl : r.comp (refl r.child r.simple r.positive) = r := rfl

theorem refl_comp (hs : M.action.Simple) (hn : 0 < M.dimension) :
    (refl M hs hn).comp r = r := rfl

theorem comp_assoc (s : r.child.Restriction) (t : s.child.Restriction) :
    (r.comp s).comp t = r.comp (s.comp t) := rfl

end Restriction
end Vector.Affine.Frame
end GI
