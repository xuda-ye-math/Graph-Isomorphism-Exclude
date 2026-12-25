module

public import GIReduce.LogSquared.Tables.LinearStep
public import GITheory.Group.Height.Outer.PSL.Normalizer.Graph

@[expose] public section

/-!
# Changing coordinates and passing to the simple quotient

Any surjection from the split special linear group may be used.
The smaller summand can be first in either the vector or the dual
coordinates. Projection does not increase a step or the leaf budget.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models
open GI.Height.OuterBudget.Projective

def opposite (F : Type) [Field F] (a b : ℕ) : MulAut (Special F a b) := graphSpecial

theorem opposite_iff (x : Special F a b) :
    opposite F a b x ∈ parabolic F a b ↔
      (∀ i j, x.val (.inr j) (.inl i) = 0) ∧
      (∀ i j, (x⁻¹).val (.inr j) (.inl i) = 0) := by
  change preserves (opposite F a b x) ∧ preserves ((opposite F a b x)⁻¹) ↔ _
  rw [← map_inv,and_comm]
  change (∀ i j, ((x⁻¹)⁻¹).val (.inr j) (.inl i) = 0) ∧ _ ↔ _
  rw [inv_inv]
  rfl

variable [DecidableEq F] (s : CoverTable F)

def specialList (n : ℕ) : Listing SL(n,F) :=
  ⟨(special s n).rows,(special s n).all⟩

def splitList (a b : ℕ) : Listing (Special F a b) :=
  let u := SpecialLinearGroup.reindex F (finSumFinEquiv (m := a) (n := b)).symm
  ⟨(specialList s (a+b)).elements.map u,fun x => by
    obtain ⟨y,rfl⟩ := u.surjective x
    exact List.mem_map_of_mem ((specialList s (a+b)).all y)⟩

variable {T : Type} [Group T] [DecidableEq T] (D : Listing T)
    (τ : RightAction T (Fin n)) (i : Fin n) (φ : Special F a b →* T)
    (ho : Function.Surjective φ) [Finite F]

def descend (hab : a ≤ b) (hr : 4 ≤ r) (hw : (Nat.card F ^ (a+b))^2 ≤ B)
    (hp : (τ.comap φ).stabilizer i ≤ parabolic F a b)
    (C : Refinement (τ.comap (φ.comp (pad a))) i B
      (((τ.comap (φ.comp (pad a))).stabilizer i).index^r)) :
    Refinement τ i B ((τ.stabilizer i).index^r) := by
  let step := split (splitList s a b) (specialList s b) (τ.comap φ) i hab hr hw hp C
  have he : ((τ.comap φ).stabilizer i).index = (τ.stabilizer i).index :=
    (τ.stabilizer i).index_comap_of_surjective ho
  exact ⟨step.last.image (splitList s a b) φ,
    projectChain D (splitList s a b) φ ho step.chain,
    Subgroup.map_le_iff_le_comap.mpr step.stops,
    (Nat.le_of_dvd Subgroup.index_pos (step.last.group.index_map_dvd ho)).trans
      (step.leaves.trans (Nat.pow_le_pow_left he.le _))⟩

include ho in
omit [DecidableEq F] [DecidableEq T] in
theorem smaller (ha : 0 < a) (hb : 0 < b)
    (hp : (τ.comap φ).stabilizer i ≤ parabolic F a b) :
    ((τ.comap (φ.comp (pad a))).stabilizer i).index < (τ.stabilizer i).index := by
  have hx := remaining_index (pad a) _ _ hp pad_inside
  have hu := Subgroup.index_comap_of_surjective (τ.stabilizer i) ho
  have hv : 0 < ((τ.comap φ).stabilizer i).index := Subgroup.index_pos
  change ((τ.comap φ).stabilizer i).index = _ at hu
  rw [← hu]
  have hd := decrease (F := F) ha hb
  exact Nat.lt_of_not_ge fun h =>
    (lt_mul_of_one_lt_right hv hd).not_ge ((Nat.mul_le_mul_right _ h).trans hx)

end GI.LogSquared.Star.Linear
