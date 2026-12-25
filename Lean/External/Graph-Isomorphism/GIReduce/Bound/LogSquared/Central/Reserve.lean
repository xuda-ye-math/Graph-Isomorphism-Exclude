module

public import GIReduce.Bound.LogSquared.Central.Scalar
public import GIReduce.Bound.LogSquared.Affine.Reserve

@[expose] public section

/-!
# Reserves for finding the final row

Each scan receives a reserve for either normal-layer search, together
with its explicit round and step caps. The number of scans counts
both strict restrictions and descent through centralizers.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.LogSquaredBudget (sum product power constant)

variable {s n m : ℕ} {α : Type 1}

def reserve (t : Tally d n m α) :=
  t.scans * (Affine.setup d n + (n^2 + n^2 * (n^2+1)))

theorem reserve_covers (t : Tally d n m α) :
    t.listed + (t.rounds + t.steps) ≤ reserve t := by
  rw [reserve,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_le_add (t.limit.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
    (Nat.add_le_add t.length (t.work.trans (Nat.mul_le_mul_right _ t.length)))

def scanA (k : ℕ) := (1*k + 1*k*2) + (Affine.setupA + 0)
def scanB (k : ℕ) := (2*k + 2*k*2) + (Affine.setupB + (12 + (12+(12+1+1))+1)+1)

theorem reserve_bound (h : N.Envelope k s)
    (t : Tally d (Fintype.card P) (N.dimension * N.dimension^2) α) :
    reserve t ≤ LogSquaredBudget (scanA k) (scanB k) s d := by
  have hp := pointSquare h
  have ht := t.bound.trans (product (dimension h) (power (dimension h) 2))
  have hs := Affine.setup_bound h
  have hr := sum hp (product hp (sum hp (constant 1 s d)))
  simp only [Nat.add_zero] at hr
  have hz := product ht (sum hs hr)
  exact hz

end GI.LogSquared.Central
