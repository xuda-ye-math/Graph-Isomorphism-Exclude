module

public import GIReduce.LogSquared.Positions.TreeDualSocleBudget

@[expose] public section

/-!
# Charge the permutation, outer, alternating and failed recognition cases
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {r : ℕ}

def fitsHigh (r K : ℕ) := K * Nat.clog 2 (r+2)^2 * r ≤ sectionBits r

theorem three_rates {a b c : ℕ} (hr : gateCost (a+b+c) ≤ r) :
    0 < r ∧ fitsHigh r a ∧ fitsHigh r b ∧ fitsHigh r c :=
  ⟨lt_of_lt_of_le (Nat.lt_add_right _ (by decide : 0 < 2)) hr,
   high_room hr (by omega : a ≤ a+b+c),high_room hr (by omega : b ≤ a+b+c),
   high_room hr (by omega : c ≤ a+b+c)⟩

theorem normal_room {x y d k s : ℕ} (h : fitsHigh r (2*x+y*d))
    (hk : k ≤ x * (Nat.clog 2 r * r)) (hs : s ≤ d*r) :
    2*Nat.clog 2 r*k + y*s ≤ sectionBits r := by
  let l := Nat.clog 2 (r+2)
  have hl : Nat.clog 2 r ≤ l := Nat.clog_mono_right _ (by omega)
  have hu : 1 ≤ l := Nat.clog_pos (by decide) (by omega)
  apply le_trans _ h
  calc
    _ ≤ 2*l*(x*(l*r)) + y*(d*r) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
        (hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)))) (Nat.mul_le_mul_left _ hs)
    _ ≤ 2*l*(x*(l*r)) + y*(d*r)*l^2 :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = _ := by dsimp [l]; ring

theorem scan_room {d t : ℕ} (hr : 0 < r) (h : fitsHigh r (2*d)) (ht : t ≤ r) :
    d * (Nat.clog 2 (r+2)^2 + t) ≤ sectionBits r := by
  let l := Nat.clog 2 (r+2)
  have hu : 1 ≤ l := Nat.clog_pos (by decide) (by omega)
  apply le_trans _ h
  calc
    _ ≤ d * (l^2*r + l^2*r) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ hr)
        (ht.trans (Nat.le_mul_of_pos_left _ (by positivity))))
    _ = _ := by dsimp [l]; ring

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

