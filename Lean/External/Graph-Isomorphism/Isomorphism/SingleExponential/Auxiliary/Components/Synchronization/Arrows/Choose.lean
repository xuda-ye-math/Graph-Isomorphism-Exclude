module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Choose
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Visible
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Stages

@[expose] public section

/-!
# Choosing tests from an ordered comparison

The local input basis at the first child is the one used for the
displayed leaves. The two generator lists for the action on the child
stabilizer and on its derived group use the given order of the letters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Comparison

open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X]
    [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (d : Hand) (A : q.DemandAt d) (lin : A.Linear)

/-- The semisimple choice used both at the small root and higher in the cover. -/
def pencils (h : Ring.jacobson (A.rules.K A.first) = ⊥) : Pencils A (Fintype.card X) := by
  have : Finite G := Finite.of_injective q.π q.inj
  exact GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.pencils A lin
    (q.localBasis d (A.c A.first)).2 q.D q.π q.inj q.u q.faithful q.gens q.top h

def relax : Relaxation A (Fintype.card X) := by
  have : Finite G := Finite.of_injective q.π q.inj
  exact choose A lin (q.localBasis d (A.c A.first)).2 q.D q.π q.inj q.u q.faithful q.gens q.top

theorem relax_pencil (h : Ring.jacobson (A.rules.K A.first) = ⊥) :
    q.relax d A lin = .pencil (q.pencils d A lin h) := by
  unfold relax choose
  rw [dite_eq_left h]
  rfl

theorem relax_radical (h : Ring.jacobson (A.rules.K A.first) ≠ ⊥) :
    q.relax d A lin = .radical h
      (GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.radicalAlgebra_ne_top_all A h) := by
  unfold relax choose
  rw [dite_eq_right h]

end GI.RAM.Auxiliary.SingleExponential.Components.Comparison
