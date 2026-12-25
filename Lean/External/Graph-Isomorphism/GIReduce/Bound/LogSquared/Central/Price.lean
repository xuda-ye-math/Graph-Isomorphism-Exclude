module

public import GIReduce.Bound.LogSquared.Central.Window

@[expose] public section

/-!
# Short intersection charges on the square

The size overhead is polynomial in the square. Only the binary solver
uses the squared logarithm of the square degree.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.Faithful GI.Faithful.Window GI.Vector.Affine GI.Tables
open GI.LogSquaredBudget (domain domain_le domain_two coefficient sum power constant)

def squareK (k : ℕ) := (k+1)*2
def testA (k c : ℕ) := coefficient (squareK k+1) c + (0+1*squareK k)*12*(19+1)
def testB (k c : ℕ) := 128*coefficient (squareK k+1) c + (16+2*squareK k+1)*12*(19+1)+1

theorem rate (B : Cyclic.Block) (k d s : ℕ) :
    Short.Rate (engine B) (Listed.limit d s k)
      (LogSquaredBudget (testA k B.fee) (testB k B.fee) s d) := by
  intro n hn u v
  let x := Short.query u v
  have he : (task x).n ≤ domain d s ^ squareK k :=
    LogSquaredBudget.square_domain (k := k+1) hn
  have hf := Listed.fee_limit (d := d) (M := s) (k := squareK k)
    (he.trans (Nat.pow_le_pow_right (by have := domain_two d s; omega) (Nat.le_succ _))) B.fee
  have hl := SmallWork.scan_bound ((task x).small.trans
    (Nat.le_self_pow (by decide : 12 ≠ 0) _)) 1
  have ht := sum (constant 16 s d) (he.trans (power (domain_le d s) (squareK k)))
  exact sum hf (hl.trans (power (power ht 12) (19+1)))

end GI.LogSquared.Central
