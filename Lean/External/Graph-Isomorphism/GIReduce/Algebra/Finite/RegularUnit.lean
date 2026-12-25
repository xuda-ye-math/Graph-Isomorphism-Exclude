module

public import GIReduce.Algebra.Finite.CutLoop
public import GITheory.Algebra.Finite.Regular

@[expose] public section

/-!
# Completing an inner inverse to a unit

Start the cut loop with the prescribed element rather than zero, using
both ambient idempotents equal to one. Adding a cut preserves the original
inner inverse equation. At termination the residual space is zero by an
injective linear self-map argument, valid over infinite fields as well.
-/

namespace GI.FiniteAlgebra.Cut

open Module

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]
  {x y a : B}

variable [DecidableEq F] [DecidableEq B] [IsSemisimpleRing B] (c : Coordinates F B)

theorem loop_preserves (k : ℕ) (s : Pair 1 1 x y) (ha : a * rem 1 x y = 0)
    (he : a*y*a = a) : a * (loop c 1 1 k x y).2 * a = a := by
  induction k generalizing x y with
  | zero => exact he
  | succ k ih =>
    simp only [loop]
    split
    · exact he
    next u hu =>
      obtain ⟨_,h₁,h₂⟩ := firstCut_some c s.rem_idem s.flip.rem_idem hu
      have t := Pair.of_inner s.rem_idem s.flip.rem_idem h₁ h₂ (inner_correct c u)
      obtain ⟨ha',he'⟩ := s.preserve t ha he
      exact ih (s.add t) ha' he'

def regularPair (a : B) : B × B :=
  loop c 1 1 c.gens.length a (inversePiece 1 1 a (inner c a))

theorem regularPair_correct [Module.Finite F B] (a : B) :
    let z := regularPair c a
    z.2*z.1 = 1 ∧ z.1*z.2 = 1 ∧ a*z.2*a = a := by
  have s := Pair.of_inner IsIdempotentElem.one IsIdempotentElem.one
    (one_mul a) (mul_one a) (inner_correct c a)
  obtain ⟨t,ht⟩ := loop_correct c c.gens.length s ((Submodule.finrank_le _).trans c.dimension_le)
  have hi := terminal_inverse F t ht
  exact ⟨hi,reverse_inverse F hi,loop_preserves c _ s s.x_rem s.xyx⟩

end GI.FiniteAlgebra.Cut
