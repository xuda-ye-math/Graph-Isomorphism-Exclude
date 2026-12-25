module

public import GIReduce.Bound.LogSquared.ScalarTable.Plain

@[expose] public section

/-!
# Restoring the whole cyclic kernel without a recursive call

The initial intersection is priced at the short wreath degree. Each
subsequent prime digit costs one binary string call. The degree of
the original cover controls only the number of such calls.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.FiniteAlgebra.Transport GI.Vector.Affine
variable {d n : ℕ} (t : TopQuestion d) (π : t.J.cover.group →* Perm n)

variable (hp : π.ker = (t.J.powerCover 1).denominator) (B : Cyclic.Block)

def solve : t.Reply × ℕ :=
  let E := Central.engine B
  let h := plain_exact t π E hp
  (Cyclic.finish t B h,(meet t π E).2 + (Cyclic.finalPairs t B h).visits * scale d^B.fee)

theorem correct : t.Good (solve t π hp B).1 := Cyclic.good t B _

open GI.LogSquaredBudget (domain domain_two coefficient sum product power)

def width (k : ℕ) := (k+1) + ((k+1)*2)
def feeA (k c : ℕ) := Central.testA (width k) c + (0+coefficient (k+1) c)
def feeB (k c : ℕ) := Central.testB (width k) c + (6+128*coefficient (k+1) c) + 1

variable {k D s : ℕ}

theorem wreath_bound (hd : d ≤ Listed.limit D s k) (hn : n ≤ d) :
    t.q + t.q*n ≤ Listed.limit D s (width k) := by
  have hq := t.short.trans hd
  exact Central.plus (domain_two D s) hq
    ((Nat.mul_le_mul hq (hn.trans hd)).trans
      (LogSquaredBudget.square_domain (k := k+1) (le_refl (domain D s ^ (k+1)))))

theorem cost (hd : d ≤ Listed.limit D s k) (hn : n ≤ d) (hs : t.J.degree ≤ s^6) :
    (solve t π hp B).2 ≤ LogSquaredBudget (feeA k B.fee) (feeB k B.fee) s D := by
  have ht := hs.trans ((Nat.pow_le_pow_left (Nat.le_add_right s 2) _).trans
    (Exact.ordinary s D 6))
  have hv := (Cyclic.visits t B (plain_exact t π (Central.engine B) hp)).trans ht
  have hm : (meet t π (Central.engine B)).2 ≤
      LogSquaredBudget (Central.testA (width k) B.fee) (Central.testB (width k) B.fee) s D :=
    Central.rate B (width k) D s (wreath_bound t hd hn) _ _
  exact sum hm (product hv (Listed.fee_limit hd B.fee))

end GI.LogSquared.ScalarTable
