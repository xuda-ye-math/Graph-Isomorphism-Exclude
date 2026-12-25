module

public import GIReduce.Auxiliary.SingleExponential.Operators.Supported
public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly
public import GIReduce.Auxiliary.SingleExponential.Operators.Probes
public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# Common tails for a supported split

Membership in the product of the two supported groups uses the
concatenated generator list. Each tail preserves all correlations
imposed by the point stabilizer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open Recursion Equiv
open scoped commutatorElement

variable {q : Instance} {f : Frame Forest.history q} {k : ℕ}
    (d : Forest.Display f (Fin k)) (H : Subgroup f.K) (l : List H)
    (top : listGroup l = ⊤) (r : Finset (Fin k))

open GI.FiniteAlgebra.Transport GI.Auxiliary.Normalization GI.Position.Batches

abbrev both := side d.parts H r ⊔ side d.parts H rᶜ

def jointList := commutators d H l r ++ commutators d H l rᶜ

include top in
theorem joint_eq : listGroup (jointList d H l r) = both d H r := by
  rw [jointList,listGroup_append,commutators_eq d H l top,commutators_eq d H l top]

include top in
theorem both_test (g : H) :
    (domain H).member (jointList d H l r) g = true ↔ g ∈ both d H r := by
  rw [Service.Domain.member_iff,joint_eq d H l top]

variable {u : ℕ} (hu : H.index ≤ u)

theorem both_index (hu : H.index ≤ u) :
    (both d H r).index ≤ (2 ^ (2*q.degree) * u)^2 := by
  let _ : Finite q.G := q.D.finite
  exact (split_index d.parts H r (q.π.comp f.K.subtype)
    (q.D.inj.comp f.K.subtype_injective)).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu) 2)

def reps (u : ℕ) := tails (both d H r) ((domain H).member (jointList d H l r))
  (both_test d H l top r) l ((2 ^ (2*q.degree) * u)^2)

include hu in
theorem reps_spec :
    (reps d H l top r u).length ≤ (2 ^ (2*q.degree) * u)^2 ∧
      Covers (both d H r) (reps d H l top r u) := by
  let _ : Finite q.G := q.D.finite
  exact tails_spec _ _ _ _ _ top (both_index d H r hu)

theorem index {G : Type} [Group G] (ρ : RightAction G (Fin u)) (o : Fin u) :
    (ρ.stabilizer o).index ≤ u :=
  (GI.Selection.index_stabilizer ρ o).trans_eq (Nat.card_fin _)

theorem size (D : Forest.Display f (Fin 3)) (i : Fin 3)
    (lower : q.degree ≤ 4 * D.parts.n i) :
    4 * (D.domain {i}ᶜ).card ≤ 3*q.degree := by
  have h := D.parts.complement {i}
  rw [show D.parts.width {i} = D.parts.n i by simp [Parts.width]] at h
  rw [D.domain_size]
  omega

end GI.Auxiliary.SingleExponential.Operators.Centers
