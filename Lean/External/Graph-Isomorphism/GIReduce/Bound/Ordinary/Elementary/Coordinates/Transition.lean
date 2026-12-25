module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Decomposition

@[expose] public section

/-!
# Induced linear maps between quotient pieces

A lift between two slots need only send the source projection kernel
into the destination kernel. Its induced map is surjective and is
characterized by a commutative square. Applying this to a group
element and its inverse later gives equal output dimensions.
-/

noncomputable section

namespace GI.Vector.Coordinates.Pieces

open Module

variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (A : Pieces F U) (B : Pieces F V) {i : A.I} {j : B.I}

instance finiteOutput [Module.Finite F U] (i : A.I) : Module.Finite F (A.W i) :=
  Module.Finite.of_surjective (A.q i) (A.onto i)

def lift (i : A.I) : A.W i →ₗ[F] U :=
  Classical.choose ((A.q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (A.onto i)))

theorem lift_eq (i : A.I) (v : A.W i) : A.q i (A.lift i v) = v :=
  LinearMap.congr_fun (Classical.choose_spec ((A.q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (A.onto i)))) v

def transition (e : U ≃ₗ[F] V) (i : A.I) (j : B.I) : A.W i →ₗ[F] B.W j :=
  (B.q j).comp (e.toLinearMap.comp (A.lift i))

variable (e : U ≃ₗ[F] V) (he : ∀ x, A.q i x = 0 → B.q j (e x) = 0)

include he in
theorem transition_eq (x : U) :
    A.transition B e i j (A.q i x) = B.q j (e x) := by
  have h := he (A.lift i (A.q i x) - x) (by rw [map_sub,A.lift_eq,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h

include he in
theorem transition_onto : Function.Surjective (A.transition B e i j) := by
  intro w
  obtain ⟨x,rfl⟩ := B.onto j w
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨_,A.transition_eq B e he y⟩

include he in
theorem transition_bound [Module.Finite F U] :
    finrank F (B.W j) ≤ finrank F (A.W i) :=
  LinearMap.finrank_le_finrank_of_surjective (A.transition_onto B e he)

end GI.Vector.Coordinates.Pieces
