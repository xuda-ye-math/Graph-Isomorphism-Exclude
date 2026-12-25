module

public import GIReduce.Bound.LogSquared.Affine.Prepare
public import GIReduce.Bound.LogSquared.Affine.Compile

@[expose] public section

/-!
# The size of the diagonal comparison

The number of rows is polynomial in the short domain. This stronger
bound is essential for the string comparison. The larger listing
threshold for a single factor does not occur in the string degree.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.LogSquaredBudget (domain domain_le coefficient sum product power constant)
variable {s k a b : ℕ}

def exponent (k : ℕ) := (k + ShortClass.degreePower) * 2

def block (k c : ℕ) := coefficient (exponent k + 1) c

theorem short (h : N.Envelope k s) (r : Ready w) :
    r.count ≤ domain d s ^ (k + ShortClass.degreePower) := by
  rw [pow_add]
  have hd : d ≤ domain d s := (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  exact r.bound.trans (Nat.mul_le_mul ((N.dimension_le h.card).trans
    (Nat.pow_le_pow_left (Chief.log_domain _ _) k)) (Nat.pow_le_pow_left hd _))

theorem cells (h : N.Envelope k s) (r : Ready w) :
    r.count*r.count ≤ domain d s ^ exponent k :=
  LogSquaredBudget.square_domain (short h r)

theorem width_bound (h : N.Envelope k s) (r : Ready w) :
    Rows.width r.count ≤ Listed.limit d s (exponent k) := by
  have ht := r.rows.two
  have hp : 0 < r.count := Nat.pos_of_ne_zero fun he => by
    rw [he,Rows.width] at ht
    contradiction
  have hh := Nat.le_mul_of_pos_right r.count hp
  rw [Rows.width,Listed.limit,pow_succ]
  exact (Nat.add_le_add_right hh _).trans ((mul_two _).symm.le.trans
    (Nat.mul_le_mul (cells h r) (LogSquaredBudget.domain_two _ _)))

theorem block_cost (h : N.Envelope k s) (r : Ready w) (c : ℕ) :
    scale (Rows.width r.count)^c ≤
      LogSquaredBudget (block k c) (128*block k c) s d :=
  Listed.fee_limit (width_bound h r) c

namespace Rows

variable (R : Rows w m) (L : ∀ v u, LinearAnswer N v u)

def work := ∑ i : Fin m, ∑ j : Fin m, (L (R.source i) (R.target j)).charge

theorem work_bound (B : ℕ) (hb : ∀ v u, (L v u).charge ≤ B) :
    R.work L ≤ m*m*B := by
  simpa only [work,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => hb (R.source i) (R.target j)))

end Rows
end GI.LogSquared.Affine
