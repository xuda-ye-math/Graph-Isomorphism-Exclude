module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDiscard
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# One width budget for every radius up to a fixed multiple of the eighth power
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

def cubeRate (a : ℕ) := 8^3 * 27 * (a+2)

theorem cube_budget {a r t : ℕ} (ht : 0 < t) (hr : r ≤ a*t^8) :
    (Nat.clog 2 (r+2))^3 ≤ cubeRate a * t := by
  let b := (a+2)*t
  have hm : r+2 ≤ (b+1)^8 := by
    have hp : 1 ≤ t^8 := Nat.one_le_pow _ _ ht
    calc
      _ ≤ (a+2)*t^8 := by rw [add_mul]; omega
      _ ≤ (a+2)^8*t^8 := Nat.mul_le_mul_right _
        (Nat.le_self_pow (by decide : 8 ≠ 0) _)
      _ = b^8 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hl : Nat.clog 2 (r+2) ≤ 8 * Nat.clog 2 (b+1) := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm,pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  refine (Nat.pow_le_pow_left hl 3).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (Quartic.clog_cube_succ b)).trans_eq (by
    dsimp [b,cubeRate]; ring)

def indexRate (a c : ℕ) :=
  c * (Named.countRate * cubeRate a + LayerCharge.rate) +
    56 * Named.countRate * cubeRate a + CFSG.Scale.outerPower * LayerCharge.rate

theorem close_budget {a c r t w u v b : ℕ} (ht : 0 < t) (hr : r ≤ a*t^8)
    (hu : t*u ≤ c * (Named.countRate * (Nat.clog 2 (r+2))^3 + LayerCharge.rate*t)*w)
    (hv : t*v ≤ 54*Named.countRate*(Nat.clog 2 (r+2))^2*w)
    (hb : t*b ≤ (2*Named.countRate*(Nat.clog 2 r)^2 +
      CFSG.Scale.outerPower*LayerCharge.rate*t)*w) :
    u+v+b ≤ indexRate a c * w := by
  have hl := cube_budget ht hr
  have hs : (Nat.clog 2 (r+2))^2 ≤ cubeRate a*t := by
    refine (Nat.pow_le_pow_right ?_ (by decide : 2 ≤ 3)).trans hl
    exact Nat.clog_pos (by decide) (by omega)
  have hk : (Nat.clog 2 r)^2 ≤ cubeRate a*t :=
    (Nat.pow_le_pow_left (Nat.clog_mono_right _ (by omega)) 2).trans hs
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_add t u]
  refine (Nat.add_le_add (Nat.add_le_add hu hv) hb).trans ?_
  have hx : c*(Named.countRate * (Nat.clog 2 (r+2))^3 + LayerCharge.rate*t)*w ≤
      c*(Named.countRate * (cubeRate a*t) + LayerCharge.rate*t)*w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ hl) _))
  refine (Nat.add_le_add (Nat.add_le_add hx (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hs))) (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))).trans_eq ?_
  unfold indexRate
  ring

end Passive

end Mixed
end GI.LogSquared.Positions
end

