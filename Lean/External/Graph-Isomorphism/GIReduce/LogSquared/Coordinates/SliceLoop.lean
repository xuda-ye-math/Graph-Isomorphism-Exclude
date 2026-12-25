module

public import GIReduce.LogSquared.Coordinates.SliceBasis

@[expose] public section

/-! # A dimension-bounded search for a rank-one idempotent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


namespace Slice
variable [FiniteDimensional E V]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

def next (s : Slice E V) : Slice E V :=
  match s.detect b with
  | .field _ => s
  | .found a ha _ => collapse b (s.lift a) (s.lift_ne a ha)

theorem advance (s : Slice E V) :
    finrank E (next b s).U = 1 ∨ finrank E (next b s).U < finrank E s.U := by
  unfold next
  cases s.detect b with
  | field hf => exact .inl (field_rank hf)
  | found a ha hn => exact .inr (s.drop b a ha hn)

theorem completes (k : ℕ) (s : Slice E V) (hk : finrank E s.U ≤ k + 1) :
    finrank E (((next b)^[k]) s).U = 1 := by
  induction k generalizing s with
  | zero =>
    have hp := finrank_pos (R := E) (M := s.U)
    exact le_antisymm hk hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases advance b s with h | h <;> omega

variable [Nontrivial V]

def primitive := (next b)^[finrank E V] (whole E V)

theorem primitive_rank : finrank E (primitive b).U = 1 :=
  completes b _ _ ((Submodule.finrank_le _).trans (Nat.le_succ _))

end Slice

end Corners

end GI.LogSquared.Coordinates.Native
end
