module

public import GITheory.Group.Wilson.Action.Triangular.Edges

@[expose] public section

/-!
# Opposite large Ree unipotent subgroups

The two half-circles of roots act with depth one on opposite flags.
This proves the 2-group property without a root collection law and
gives a uniform exponent bound over every field with a twist.
-/

namespace GI.Wilson

open Triangular

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

def positive (hτ : Twist τ) : Subgroup (group τ) :=
  ⨆ i : Fin 16, ⨆ _ : i.val < 8, X hτ i

def negative (hτ : Twist τ) : Subgroup (group τ) :=
  ⨆ i : Fin 16, ⨆ _ : 8 ≤ i.val, X hτ i

theorem X_le_positive (hτ : Twist τ) {i : Fin 16} (hi : i.val < 8) :
    X hτ i ≤ positive hτ :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem X_le_negative (hτ : Twist τ) {i : Fin 16} (hi : 8 ≤ i.val) :
    X hτ i ≤ negative hτ :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem X_le_flag (hτ : Twist τ) (i : Fin 16) :
    X hτ i ≤ (flag F (rootLevel i) 1).subgroupOf (group τ) := by
  intro g hg
  obtain ⟨a,b,he⟩ := (mem_X hτ i g).mp hg
  rw [Subgroup.mem_subgroupOf,← he]
  exact ⟨root_depth hτ i a b,by rw [rootElt_inv]; exact root_depth hτ i _ _⟩

theorem positive_le_flag (hτ : Twist τ) :
    positive hτ ≤ (flag F level 1).subgroupOf (group τ) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  simpa only [rootLevel,ite_eq_left hi] using X_le_flag hτ i

theorem negative_le_flag (hτ : Twist τ) :
    negative hτ ≤ (flag F opposite 1).subgroupOf (group τ) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  simpa only [rootLevel,ite_eq_right (not_lt.mpr hi)] using X_le_flag hτ i

variable {g : group τ}

theorem positive_depth (hτ : Twist τ) (hg : g ∈ positive hτ) :
    Depth level 1 g.val := (positive_le_flag hτ hg).1

theorem negative_depth (hτ : Twist τ) (hg : g ∈ negative hτ) :
    Depth opposite 1 g.val := (negative_le_flag hτ hg).1

theorem positive_pow (hτ : Twist τ) (hg : g ∈ positive hτ) : g ^ 32 = 1 :=
  Subtype.ext ((positive_depth hτ hg).pow_eq_one 5
    (fun i => (level_le i).trans_lt (by decide)))

theorem negative_pow (hτ : Twist τ) (hg : g ∈ negative hτ) : g ^ 32 = 1 :=
  Subtype.ext ((negative_depth hτ hg).pow_eq_one 5
    (fun i => (Nat.sub_le 24 (level i)).trans_lt (by decide)))

theorem positive_isPGroup (hτ : Twist τ) : IsPGroup 2 (positive hτ) := by
  intro u
  exact ⟨5,Subtype.ext (positive_pow hτ u.property)⟩

theorem negative_isPGroup (hτ : Twist τ) : IsPGroup 2 (negative hτ) := by
  intro u
  exact ⟨5,Subtype.ext (negative_pow hτ u.property)⟩

theorem positive_disjoint_negative (hτ : Twist τ) : Disjoint (positive hτ) (negative hτ) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  exact Subtype.ext (separation (fun i j => (opposite_lt i j).mp)
    ((positive_depth hτ hx).weaken (Nat.zero_le 1)) (negative_depth hτ hy))

end GI.Wilson
