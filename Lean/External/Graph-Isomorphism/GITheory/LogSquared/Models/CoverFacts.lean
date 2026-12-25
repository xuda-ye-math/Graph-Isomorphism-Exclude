module

public import GITheory.LogSquared.Models.ScalarCenter
public import GITheory.LogSquared.Classical.SpOddFlag
public import GITheory.LogSquared.Classical.SpEvenFlag
public import GITheory.LogSquared.Classical.SuFlag

@[expose] public section

/-!
# The external group facts used after recognition
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge

/-- The joint check supplies all three facts from the pinned group library.
No recognition procedure or representation data occur in this interface. -/
structure CoverFacts : Prop where
  sl : ∀ {F : Type} [Field F] [Fintype F] {n : ℕ}, 3 ≤ n →
    CentralSections.{0} SL(n+2,F)
  sp : ∀ {F : Type} [Field F] [Finite F] {p r n : ℕ} [Fact p.Prime] [CharP F p],
    Nat.card F = p^r → 1 ≤ r → 8 ≤ n → CatalogCover (StatedSp n F)
  su : ∀ {F : Type} [Field F] [Finite F] {p r n : ℕ} [Fact p.Prime] [CharP F p],
    Nat.card F = (p^r)^2 → 1 ≤ r → 16 ≤ n → CatalogCover (StatedSU n (p^r) F)

variable {n p r : ℕ} [hp : Fact p.Prime] [Fintype F] [CharP F p]

theorem CoverFacts.sp_ladder (c : CoverFacts) (hF : Nat.card F = p^r) (hr : 1 ≤ r)
    (hn : 10 ≤ n) : ∃ a, a ≤ 4 ∧
      Ladder.{0} ((Fin n ⊕ Fin n) → F) p (p^r) a (MonoidHom.id (StatedSp n F)) (2*n) := by
  have cover (j : ℕ) (hj : 8 ≤ j) : CatalogCover (StatedSp j F) := c.sp hF hr hj
  by_cases he : p = 2
  · subst p
    exact ⟨4,le_rfl,Twist.Data.Symplectic.even_ladder cover hF (by omega)⟩
  have h2 : (2 : F) ≠ 0 := by
    intro hm
    have hdv := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using hm)
    exact he ((Nat.prime_two.eq_one_or_self_of_dvd p hdv).resolve_left hp.out.ne_one)
  exact ⟨2,by decide,Twist.Data.Symplectic.odd_ladder cover hF h2 (by omega)⟩

end GI.LogSquared.Models

