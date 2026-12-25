module

public import GITheory.Auxiliary.SingleExponential.Central.Semilinear
public import GITheory.Auxiliary.SingleExponential.Central.Partition

@[expose] public section

/-!
# Prescriptions on all orbits

Each orbit supplies a field-fixed refinement, a reciprocal action and a
field generator. The arguments of the resulting rule have a permutation
basis with only the binary orbit digits beyond the shared coordinates.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable {Q : Type} {P : Prescription F G I}
variable {X : Type} [Fintype X] [DecidableEq X] {π : G →* Equiv.Perm X}

open Encoding

structure Chart (P : Prescription F G I) (π : G →* Equiv.Perm X) where
  J : Type
  [enum : Fintype J]
  [test : DecidableEq J]
  E : P.Expansion π J
  T : Type
  [numbers : Fintype T]
  [equal : DecidableEq T]
  [inhabited : Nonempty T]
  C : Coupling E.R E.B.L E.B.D T
  matchD : C.d = E.B.matrix
  a : E.B.L
  generator : Algebra.adjoin F ({a} : Set E.B.L) = ⊤
  copies : Nat.card J ≤ 2 ^ (2 * Fintype.card X) * Nat.card I
  size : Nat.card T ≤ 2 ^ (498 * Fintype.card X)

attribute [instance] Chart.enum Chart.test Chart.numbers Chart.equal Chart.inhabited

namespace Chart

variable (C : P.Chart π)

abbrev U := C.E.enlarged C.T

abbrev op := C.E.ops C.C C.a

abbrev includeMap := C.E.inclusion C.T

theorem encoding : Exact (Expansion.action π) C.op C.includeMap P.Allowed :=
  C.E.encoding C.C C.matchD C.a C.generator

theorem first : C.op (.inl 0) = 1 := rfl

theorem second : C.op (.inl 1) = LinearMap.prodMap LinearMap.id 0 := rfl

end Chart

namespace Partition

variable [Fintype Q] [DecidableEq Q] (R : P.Partition Q) (C : ∀ q, (R.sub q).Chart π)
    {r : ℕ} (tag : Q → Fin r → Bool)

abbrev U := ∀ q, (C q).U

abbrev includeMap := includeAll R.group fun q => (C q).includeMap

abbrev op := bundle tag fun q => (C q).op

abbrev Tests (X : Type) [Fintype X] [DecidableEq X] (r : ℕ) := Fin r ⊕ Expansion.Tests X

abbrev arguments (π : G →* Equiv.Perm X) (r : ℕ) := extra r (Expansion.action π)

theorem encoding (ht : Function.Injective tag) :
    Exact (arguments π r) (R.op C tag) (R.includeMap C) P.Allowed :=
  parallel tag ht R.group (fun q => (C q).encoding) R.criterion

abbrev recipe [Fintype (Tests X r)] := rule (arguments π r) (R.op C tag)

omit [Fintype Q] [DecidableEq Q] in
theorem first : R.op C tag (.inr (.inl 0)) = 1 := by
  apply LinearMap.ext
  exact fun _ => rfl

omit [Fintype Q] [DecidableEq Q] in
theorem second : R.op C tag (.inr (.inl 1)) =
    LinearMap.piMap fun _ => LinearMap.prodMap LinearMap.id 0 := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem unital [Fintype (Tests X r)] : (R.recipe C tag).Unital :=
  Encoding.unital _ _ (.inr (.inl 0)) (R.first C tag) (fun _ => rfl)

theorem width (X : Type) [Fintype X] [DecidableEq X] (r : ℕ) :
    Nat.card (Tests X r) ≤ 2 ^ (16006 * Fintype.card X) + Fintype.card X + 10 + r := by
  rw [Nat.card_sum,Nat.card_fin]
  have := Expansion.tests_width X
  omega

end Partition

end Prescription
end GI.Auxiliary.SingleExponential.Central
