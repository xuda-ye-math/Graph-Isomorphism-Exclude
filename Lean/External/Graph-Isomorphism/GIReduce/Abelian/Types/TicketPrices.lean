module

public import GIReduce.Abelian.Types.Schedule
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Aggregate mass and local prices in a principal dialogue

The z squared vector calls and the single preliminary call each
contribute at most the fourth power of the total rounded weight.
The available table contributes to the local price only.
-/

namespace GI.Vector.Affine.Frame.Types.Ticket

open GI.FiniteAlgebra GI.Abelian.Types

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {s : List N.G} [(listGroup s).Normal]
    {Q : Type} [Group Q] {D : Projection (listGroup s) Q} {C : D.Chart N.action}

def localPrice (w : ℕ) (t : Ticket N s D C) := if t.top then w else 0

def mass (v r : ℕ) (t : Ticket N s D C) :=
  if t.vector then v else if t.new then r else 0

variable (l : List (Ticket N s D C))

theorem price_sum (w : ℕ) : (l.map (localPrice w)).sum = l.countP top * w := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih,localPrice,add_mul,add_comm]
    split <;> simp

theorem mass_sum (v r : ℕ) :
    (l.map (fun t => (t.mass v r : ℝ)^4)).sum =
      (l.countP vector : ℝ) * (v : ℝ)^4 + (l.countP new : ℝ) * (r : ℝ)^4 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,List.countP_cons]
    cases t <;> simp [mass,vector,new,add_mul,add_assoc,add_comm,add_left_comm]

variable {l} {z : ℕ} (h : Budget l (z^2))

include h in
theorem Budget.price (w : ℕ) : (l.map (localPrice w)).sum ≤ w := by
  rw [price_sum]
  exact mul_le_of_le_one_left (Nat.zero_le _) h.available

include h in
theorem Budget.fourth (v r e : ℕ) (hr : r = z * v) (he : r ≤ 2 * e) :
    (l.map (fun t => (t.mass v r : ℝ)^4)).sum ≤ (0:ℝ)^4 + 32 * (e:ℝ)^4 := by
  have hv : (l.countP vector : ℝ) ≤ (z:ℝ)^4 := by
    have hz : z^2 ≤ z^4 := by
      cases z with
      | zero => decide
      | succ n => exact Nat.pow_le_pow_right (by omega) (by decide)
    exact_mod_cast h.homogeneous.trans hz
  have h₁ : (l.countP vector : ℝ) * (v:ℝ)^4 ≤ (r:ℝ)^4 := by
    rw [hr,Nat.cast_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have h₂ : (l.countP new : ℝ) * (r:ℝ)^4 ≤ (r:ℝ)^4 :=
    mul_le_of_le_one_left (by positivity) (by exact_mod_cast h.preliminary)
  have he' : (r:ℝ) ≤ 2 * (e:ℝ) := by exact_mod_cast he
  rw [mass_sum]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' 4)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end GI.Vector.Affine.Frame.Types.Ticket
