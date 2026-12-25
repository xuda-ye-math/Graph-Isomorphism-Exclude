module

public import GITheory.LogSquared.Classical.Absolute

@[expose] public section

/-!
# Rational fourth-power coordinates from a parabolic flag

The theorem uses the projective matrices of the input. The genuine
group action used by the fixed equations is recovered from an explicit
enumeration, independently of the chosen splitting.
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module
universe u

variable {E K X : Type u} [Field E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {G J : Type} [Group G] [Group.IsPerfect G] [Group J]
    {A : Type*} [MulAction G A] [Fintype A]
    {ℓ q a s : ℕ} [Fact ℓ.Prime]
    (flag : Ladder.{u} A ℓ q a (MonoidHom.id G) s) (sg : CentralSections.{u} G)
    (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) (hs : 20 ≤ s)
    (hn : 1 < Fintype.card A) (hc : Fintype.card A ≤ q^(2*s))
    (Q : ProjectiveRight E J X) (μ : G →* J)
    (hi : Absolute K Q μ) (hd : 2 ≤ finrank E X)

include flag sg hℓ hq ha hs hn hc hi hd

theorem Ladder.search_bound (τ : G →* (X ≃ₗ[E] X)) (hτ : ∀ g, Align Q μ g (τ g)) :
    SearchSpans τ A ∧ q^s ≤ (finrank E X)^4 := by
  have hdim : 2 ≤ finrank K (TensorProduct E K X) := by
    rw [Module.finrank_baseChange]
    exact hd
  have : Nontrivial (TensorProduct E K X) :=
    finrank_pos_iff.mp (show 0 < finrank K (TensorProduct E K X) by omega)
  have hir := hi.simple K Q μ τ hτ
  have hm := simple_moved K _ hir hdim
  obtain ⟨t,h,ht⟩ := flag.tracks sg hℓ hq ha _ (extendAction K τ) hir
  refine ⟨h.spans τ hir (ht hs hm) hn hc,?_⟩
  have bound := h.2.1
  rw [Module.finrank_baseChange] at bound
  exact (Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ (ht hs hm))).trans bound

theorem Ladder.search (τ : G →* (X ≃ₗ[E] X)) (hτ : ∀ g, Align Q μ g (τ g)) :
    SearchSpans τ A :=
  (flag.search_bound sg hℓ hq ha hs hn hc Q μ hi hd τ hτ).1

theorem Ladder.output [Finite J] [Fintype G] [DecidableEq G]
    {table : List G} (hall : ∀ g, g ∈ table) :
    SearchSpans (reader (sg.projective Q μ) hall) A ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^772 * μ.range.index)) := by
  have hτ := reader_spec (sg.projective Q μ) hall
  have h := flag.search sg hℓ hq ha hs hn hc Q μ hi hd _ hτ
  exact ⟨h,search_family _ Q μ hτ h (by omega)⟩

end GI.LogSquared.Classical.Twist.Data
