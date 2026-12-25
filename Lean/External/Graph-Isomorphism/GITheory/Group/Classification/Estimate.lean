module

public import GITheory.Group.Classification.Root
public import GITheory.Group.Unitary.Projective
public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# A pointwise estimate for an individual simple group

The local estimate accepts evidence for the particular group being
considered. Exhaustion of the finite simple groups is stated separately
in the module on explicit models.
-/

namespace GI.Simple
universe u

/-- The classical matrix groups, with the derived quadratic isometry
group used for orthogonal type in all characteristics. -/
def ClassicalFamily (T : Type u) [Group T] : Prop :=
  ProjectiveLinear.{u,0} T ∨ ProjectiveSymplectic.{u,0} T ∨
    ProjectiveUnitary.{u,0} T ∨ ProjectiveOrthogonal.{u,0} T

/-- One piece of size evidence about T. -/
def SizeCase (T : Type u) [Group T] (b : ℕ) : Prop :=
  NaturalAlternating T ∨ ClassicalFamily T ∨ BoundedRoot.{u,0} T b

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
  {b d : ℕ}

theorem SizeCase.remaining (h : SizeCase T b) (hd : EmbedsSym d T)
    (ho : d^128 < Nat.card T) (ha : ¬ NaturalAlternating T)
    (hl : ¬ ProjectiveLinear.{u,0} T) (hs : ¬ ProjectiveSymplectic.{u,0} T)
    (hw : ¬ PairedLinear.{u,0} T 4) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ((2*b)^2) := by
  have hn : ¬ (Nat.card T ≤ d^128 ∨ PairedLinear.{u,0} T 4) :=
    fun he => he.elim ho.not_ge hw
  rcases h with hA|hC|hB
  · exact (ha hA).elim
  · rcases hC with hL|hS|hU|hO
    · exact (hl hL).elim
    · exact (hs hS).elim
    · exact (hn (hU.alternative hd)).elim
    · exact (hn (hO.alternative hd)).elim
  · exact hB.small_aut hd

end GI.Simple
