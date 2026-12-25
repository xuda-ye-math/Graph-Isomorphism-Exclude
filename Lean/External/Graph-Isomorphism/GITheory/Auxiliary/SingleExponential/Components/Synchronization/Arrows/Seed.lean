module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Translate

@[expose] public section

/-!
# A local seed from a small orbit in the commutant

The vector search is made over the full center, on the derived subgroup.
We then add the translates by the remaining labels and return to the
original scalar coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate Module

section Embedded

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (z : Z) [∀ i, IsSimpleRing (C i)] [∀ i, Finite (C i)]
    (x : operators (D.K z))

def embedded : Submodule F (C (c z)) :=
  (total (stabilizerAction D z) (tests D z x)).map (operators (D.K z)).val.toLinearMap

theorem embedded_one : 1 ∈ embedded D z x :=
  ⟨1, le_total _ _ (Escape.unit (derivedAction D z) x), rfl⟩

theorem embedded_self : x.val ∈ embedded D z x :=
  ⟨x, le_total _ _ (Escape.seed (derivedAction D z) x), rfl⟩

theorem embedded_commutes (t : C (c z)) (ht : t ∈ embedded D z x) : Commutes D z t := by
  obtain ⟨u, _, rfl⟩ := ht
  exact operator_commutes D z u

theorem embedded_scalar (r : C (c z)) (hr : r ∈ Subalgebra.center F (C (c z)))
    (t : C (c z)) (ht : t ∈ embedded D z x) : r * t ∈ embedded D z x := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact ⟨_, total_scalar D z x ⟨r, hr⟩ hu, rfl⟩

theorem embedded_step (g : G) (e : σ.act z g = z) {t : C (c z)}
    (ht : t ∈ embedded D z x) : carry D e t ∈ embedded D z x := by
  obtain ⟨u, hu, rfl⟩ := ht
  let h : σ.stabilizer z := ⟨g, (σ.mem_stabilizer _ _).mpr e⟩
  exact ⟨_, total_invariant (stabilizerAction D z) _ h u hu, stabilizerAction_apply D z h u⟩

theorem embedded_stable (g : G) (e : σ.act z g = z) (t : C (c z)) :
    t ∈ embedded D z x ↔ carry D e t ∈ embedded D z x := by
  refine ⟨embedded_step D z x g e, fun ht => ?_⟩
  have hcomm := (carry_commutes D e t).mpr (embedded_commutes D z x _ ht)
  have hi := (σ.act_eq_iff z z g).mp e
  have h := embedded_step D z x g⁻¹ hi ht
  rwa [← carry_chain D hi e hcomm, carry_label D (inv_mul_cancel g) _ (σ.act_one z),
    carry_one D hcomm] at h

theorem embedded_rank {s : ℕ}
    (small : finrank (Subalgebra.center F (C (c z))) (Escape.test (derivedAction D z) x) ≤
      2 ^ (8003*s) + 1)
    (l : List (σ.stabilizer z)) (length : l.length ≤ 2 ^ (2*s))
    (cover : ∀ g, ∃ r ∈ l, g * r⁻¹ ∈ commutator (σ.stabilizer z)) :
    finrank F (embedded D z x) ≤
      finrank F (Subalgebra.center F (C (c z))) * 2 ^ (8005*s+1) := by
  let K := Subalgebra.center F (C (c z))
  let V := tests D z x
  have : Finite (operators (D.K z)) := Finite.of_injective Subtype.val Subtype.val_injective
  have : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  have e : finrank F V = finrank F K * finrank K (Escape.test (derivedAction D z) x) :=
    (finrank_mul_finrank F K (Escape.test (derivedAction D z) x)).symm
  have bound : finrank F V ≤ finrank F K * 2 ^ (8003*s+1) := by
    rw [e, pow_succ, mul_two]
    exact Nat.mul_le_mul_left _ (small.trans (Nat.add_le_add_left Nat.one_le_two_pow _))
  rw [embedded, ← (Submodule.equivMapOfInjective (operators (D.K z)).val.toLinearMap
    Subtype.val_injective _).finrank_eq, ← translates_eq _ _ l cover (tests_closed D z x)]
  refine (translates_rank _ _ l).trans ((Nat.mul_le_mul length bound).trans ?_)
  rw [mul_left_comm, ← pow_add, show 2*s+(8003*s+1) = 8005*s+1 by omega]

end Embedded

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}

/-- A single compact orbit and a transversal determine the seed at a chosen leaf. -/
def makeSeed (A : Demand P R x y d) [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    (z : A.Index) (u : operators (A.rules.K z))
    (outside : u.val ∉ Subalgebra.center F (Corner (A.c z)))
    (small : finrank (Subalgebra.center F (Corner (A.c z)))
      (Escape.test (F := Subalgebra.center F (Corner (A.c z))) (derivedAction A.rules z) u) ≤ 2 ^ (8003*s) + 1)
    (l : List (A.action.stabilizer z)) (length : l.length ≤ 2 ^ (2*s))
    (cover : ∀ g, ∃ r ∈ l, g * r⁻¹ ∈ commutator (A.action.stabilizer z)) :
    Seed A z s where
  T := embedded A.rules z u
  one := embedded_one A.rules z u
  nonscalar := ⟨_, embedded_self A.rules z u, outside⟩
  scalar := embedded_scalar A.rules z u
  comm := embedded_commutes A.rules z u
  stable := embedded_stable A.rules z u
  width := embedded_rank A.rules z u small l length cover

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
