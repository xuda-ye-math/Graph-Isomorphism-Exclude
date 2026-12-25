module

public import GIReduce.LogSquared.Positions.TreeDualPickJoint
public import GIReduce.LogSquared.Positions.TreeDualChosenSum

@[expose] public section

/-! # The first occurrences consume at most half of the old score -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup Function
open GI.Abelian.Heavy.Normalizer GI.Service
open scoped _root_.Classical
namespace Pick
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)
variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)
variable (k : Pick (axisAt s f))
variable [∀ i, Fintype (J i)] {w : I → ℕ} (a : ∀ i, Account p r (w i) (s i))

def piece (j : ↥(leaders U)) : Piece (k.factor s f j) p r :=
  (a (k.index j).1).piece (k.index j).2

variable [Fintype I] [Fintype ↥(leaders (axisAt s f))]

theorem total :
    (∑ i, (a i).fixedWidth) + (∑ j, (k.piece s f a j).width) ≤ ∑ i, w i := by
  let c (x : Σ i, J i) := ((a x.1).piece x.2).width
  have h : (∑ j, (k.piece s f a j).width) ≤ ∑ x, c x :=
    Finset.sum_le_sum_of_injOn k.index k.index.injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  rw [Fintype.sum_sigma] at h
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (a i).total

variable [∀ i j, IsSimpleGroup (T i j)] [∀ i j, Group.IsPerfect (T i j)]
    [∀ i j, Finite (T i j)] [Finite H] (A : Named H I) [∀ i, Finite (A.E i)] {t : ℕ}

theorem half (main : CFSG) (hf : ∀ i, Surjective (f i))
    (hp : Small (sectionBits r) P) (gap : Gap A q.ker t) (ht : 64 * Named.orderRate ≤ t) :
    (∑ j, (k.piece s f a j).weight) ≤ A.squareCost / 2 := by
  have h := k.contracted s f q A main hf hp gap (C := 128)
    (fun j => (k.piece s f a j).weight) (fun j => (k.piece s f a j).matrix)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (4*t))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right 2 h).trans (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega))

end Pick

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
