module

public import GIReduce.Bound.LogSquared.Affine.Fee

@[expose] public section

/-!
# Structural reserves for the nonprincipal search

The two listing reserves cover different branches of marker selection.
No automorphism group is listed. Arithmetic inside the local algorithms
is separate from these counts.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.LogSquaredBudget (domain domain_le coefficient sum product power constant)
variable {s k a b : ℕ}

open GI.Tables.Fixed.Recognition

def setup (d n : ℕ) := Job.Seed.cap d Chief.tablePower + listingBound d n

def setupA := max 33 Chief.tablePower + (1*GI.Tables.Fixed.Recognition.cutoff + 0)
def setupB := 0 + (2*GI.Tables.Fixed.Recognition.cutoff + (2+6)*4 + 1) + 1

theorem setup_bound (h : N.Envelope k s) :
    setup d (Fintype.card P) ≤ LogSquaredBudget setupA setupB s d := by
  have hc : Job.Seed.cap d Chief.tablePower ≤
      LogSquaredBudget (max 33 Chief.tablePower) 0 s d := by
    rw [Job.Seed.cap,LogSquaredBudget.scale,pow_zero,mul_one]
  have hd : d+2 ≤ domain d s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp := h.degree.trans ((Nat.pow_le_pow_left (Nat.le_add_right s 2) _).trans
    (Exact.ordinary s d 6))
  exact sum hc (sum (power (hd.trans (domain_le d s)) GI.Tables.Fixed.Recognition.cutoff)
    (power (product (constant 2 s d) hp) 4))

theorem search_bound (h : N.Envelope k s) (r : x.SearchResult (Fintype.card P ^ 2)) :
    r.rounds + r.steps ≤ LogSquaredBudget 0 39 s d := by
  have hp : Fintype.card P^2 ≤ LogSquaredBudget 0 12 s d := by
    rw [show 12 = 6*2 from rfl]
    exact power (h.degree.trans ((Nat.pow_le_pow_left (Nat.le_add_right s 2) _).trans
      (Exact.ordinary s d 6))) 2
  have hr := r.length.trans hp
  have ht := sum hr (r.bound.trans (product hr (sum hp (constant 1 s d))))
  exact ht

def matrixA (k c a : ℕ) := setupA + ((1*exponent k + a) + block k c)
def matrixB (k c b : ℕ) := setupB + ((2*exponent k + b) + 128*block k c + 1) + 1

variable (r : Ready w) (L : ∀ v u, LinearAnswer N v u)

def matrixCost (c : ℕ) :=
  setup d (Fintype.card P) + (r.rows.work L + scale (Rows.width r.count)^c)

theorem matrix_bound (h : N.Envelope k s) (c : ℕ)
    (hl : ∀ v u, (L v u).charge ≤ LogSquaredBudget a b s d) :
    matrixCost r L c ≤ LogSquaredBudget (matrixA k c a) (matrixB k c b) s d := by
  have hm := (cells h r).trans (power (domain_le d s) (exponent k))
  have hw := (r.rows.work_bound L _ hl).trans
    (product hm (le_refl (LogSquaredBudget a b s d)))
  exact sum (setup_bound h) (sum hw (block_cost h r c))

end GI.LogSquared.Affine
