module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Solve

@[expose] public section

/-!
# Ordered source lifts and the target transfer

The branch decision only examines the given list. Generation proves
that the same deterministic correction routine succeeds on every
group element, yielding a family with the displayed generator values.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches MulOpposite Module

variable {p : ℕ} [Fact p.Prime] {G W Z : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W]
    {B : Family (ZMod p) G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c) {m : ℕ} (b : Basis (Fin m) (ZMod p) B.coeff)

def Successful (l : List G) : Prop :=
  (∃ u, Target D 1 u) ∧ ∀ j : Fin l.length, ∃ u, Source D (l.get j) u

variable {D} {l : List G}

namespace Successful

variable (hl : listGroup l = ⊤) (h : Successful D l)

include h in
theorem transfer : (seek D b D.V).isSome := (target_test D b).mpr h.1

include hl h in
theorem atLabel (g : G) : (seek D b (anchors D g)).isSome := by
  apply (source_test D b g).mpr
  apply every D l hl _ g
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact h.2 i

def finish : Complete D where
  lift g := lift B g ((seek D b (anchors D g)).get (h.atLabel b hl g))
  source g := by
    apply (source_iff D (permitted _ _)).mpr
    rw [adjust]
    exact seek_some D b (Option.some_get _).symm
  shift := lift B 1 ((seek D b D.V).get (h.transfer b))
  target := by
    apply (shift_iff D (permitted _ _)).mpr
    rw [adjust]
    exact seek_some D b (Option.some_get _).symm

end Successful

end GI.Auxiliary.SingleExponential.Components.Common
