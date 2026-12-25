module

public import GITheory.Bound.Layers.Orbit
public import GIReduce.LogSquared.Coordinates.PreviousBall

@[expose] public section

/-! # A countdown and one accumulated matrix recover the lifted value -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Peel
open scoped commutatorElement
open GI.LogSquared.Classical

variable {G H : Type} [Group G] [DecidableEq G] [Finite G] [Group.IsPerfect G]
    (s : List G) (hs : ∀ x, x ∈ s) (g : G)

def rest : ℕ → G
  | 0 => g
  | i+1 => residual s (Nat.card G - i - 1) (rest i)

include hs in
theorem atStep (i : ℕ) : rest s g i ∈ ball s (Nat.card G - i) := by
  induction i with
  | zero => exact start s hs g
  | succ i ih =>
    rw [rest,← Nat.sub_sub]
    exact along s hs ih

include hs in
theorem pairAt (i : ℕ) :
    let n := Nat.card G - i - 1
    let r := rest s g i
    (s.product s).find? (test s n r) = some (pick s n r) := by
  apply found s hs
  have h := atStep s hs g i
  by_cases hle : i < Nat.card G
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.card G - i)]
  · rw [Nat.sub_eq_zero_of_le (by omega : Nat.card G ≤ i)] at h ⊢
    exact (Sift.stages_extend (Service.right G) 1 (NormalList.commutators s s)
      (Nat.zero_le 1)).sublist.subset h

variable [Group H] (ρ : G →* H)

def accumulated (i : ℕ) := (ρ (rest s g i))⁻¹ * ρ g

omit [Finite G] [Group.IsPerfect G] in
theorem initial : accumulated s g ρ 0 = 1 := by simp [accumulated,rest]

omit [Finite G] [Group.IsPerfect G] in
theorem advance {r : G → H} (correct : Words.Correct r ρ) (i : ℕ) :
    let z := pick s (Nat.card G - i - 1) (rest s g i)
    accumulated s g ρ (i+1) = ⁅r z.2,r z.1⁆ * accumulated s g ρ i := by
  dsimp only [accumulated,rest,residual]
  rw [correct, map_mul, mul_inv_rev, ← map_inv, commutatorElement_inv, mul_assoc]

include hs in
theorem last : accumulated s g ρ (Nat.card G) = ρ g := by
  have h := atStep s hs g (Nat.card G)
  rw [Nat.sub_self] at h
  have he : rest s g (Nat.card G) = 1 := List.mem_singleton.mp h
  rw [accumulated,he,map_one,inv_one,one_mul]

end Peel

end GI.LogSquared.Coordinates.Native
end
