module

public import GIReduce.LogSquared.Tables.Search

@[expose] public section

/-!
# Stopping tests inside a matrix descent

The current action need not be transitive. Compare the index of the
point stabilizer, not the number of points, to both cutoffs.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

section
variable {G : Type} [Group G] (D : Listing G) (τ : RightAction G (Fin n)) (i : Fin n)

def point : Node G :=
  ⟨τ.stabilizer i,fun g => decidable_of_iff (τ.act i g = i) Iff.rfl⟩

def orbitIndex : ℕ := ((point τ i).points D).length

theorem orbitIndex_eq : orbitIndex D τ i = (τ.stabilizer i).index :=
  (point τ i).count D

def oneStep (hr : 1 ≤ r) (h : orbitIndex D τ i ≤ B) :
    Refinement τ i B ((τ.stabilizer i).index^r) := by
  have := D.finite
  have hw : (point τ i).group.relIndex (top G).group ≤ B := by
    change (τ.stabilizer i).relIndex ⊤ ≤ B
    rw [Subgroup.relIndex_top_right,← orbitIndex_eq D]
    exact h
  exact ⟨point τ i,extend D (U := top G) le_top hw (.full _ rfl),le_rfl,
    (pow_one _).ge.trans (Nat.pow_le_pow_right Subgroup.index_pos hr)⟩
end

variable [DecidableEq F] [Finite F] (s : CoverTable F) (τ : RightAction SL(m,F) (Fin n))
    (i : Fin n)

def allSteps (hw : (Nat.card F^m)^2 ≤ B)
    (h : (specialList s m).elements.length ≤ (orbitIndex (specialList s m) τ i)^r) :
    Refinement τ i B ((τ.stabilizer i).index^r) := by
  have hsize : Nat.card SL(m,F) ≤ (orbitIndex (specialList s m) τ i)^r :=
    (special s m).length.ge.trans h
  have h₁ : Nat.card F^m ≤ B := (pow_one _).ge.trans
    ((Nat.pow_le_pow_right (Nat.pow_pos Nat.card_pos) (by decide : 1 ≤ 2)).trans hw)
  let C := byBasis SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective (Equiv.refl _)
    (specialList s m) (specialList s m) (MonoidHom.id _) Function.surjective_id τ i h₁ hsize
  exact ⟨C.last,C.chain,C.stops,C.leaves.trans_eq (by rw [orbitIndex_eq])⟩

end GI.LogSquared.Star.Linear
