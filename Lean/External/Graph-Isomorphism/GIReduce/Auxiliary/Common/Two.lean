module

public import GIReduce.Auxiliary.Common.Lists

@[expose] public section

/-!
# Two history tests against the same target

A proper result carries the complete physical input for one projected
task and a proof that every original solution passes that task. Both
successes are retained for simultaneous recentering.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t)
    (T : Set (G × H))

abbrev Failure (A : Side F G V) (B : Side F H V) (x : V) (T : Set (G × H)) (n : ℕ) :=
  Branch A x (Prod.fst '' T) n ⊕ Branch B x (Prod.snd '' T) n

variable [Finite M] [DecidableEq F] [Finite (RowEnd F V)]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def probe {C D : Subalgebra F M} (a : Rows C t) (b : Rows D t)
    (y z u : Mˣ) (he : T = R.impose A B C D y z u) :
    Failure A B R.x T n ⊕
    (f.support.Origin C y f.gens × g.support.Origin D.op (turn z) g.gens) := by
  have hl : Prod.fst '' T ⊆ R.history C y A := by rw [he]; exact left_image
  have hr : Prod.snd '' T ⊆ R.flip.history D.op (turn z) B := by rw [he]; exact right_image
  match f.inspect a.list a.span d y hl with
  | .inl bad => exact .inl (.inl bad)
  | .inr l =>
    match g.inspect b.turn.list b.turn.span d (turn z) hr with
    | .inl bad => exact .inl (.inr bad)
    | .inr r => exact .inr (l,r)

namespace Supports.Origin

variable {s : R.flip.Supports B} {D : Subalgebra F M} {z : Mˣ} {l : List H}

omit [DecidableEq F] [Finite (RowEnd F V)] in
theorem as_left (o : s.Origin D.op (turn z) l) :
    R.flip.Label B 1 (turn (back o.unit)) ∧ (z⁻¹ * back o.unit).val ∈ D := by
  rw [turn_back]
  exact ⟨o.identity,o.shift⟩

end Supports.Origin

end Regular

end GI.Auxiliary.Common
