module

public import GIReduce.Bound.Height.Pair.Target

@[expose] public section

/-!
# An ordinary internal request for the paired upper call

The degree is twice the input degree. The simple section bound
is required on the quotient alone. The reply is transported to
the original two-copy group by a computed inverse.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (hb : j.cover.denominator ≤ B.group) (hB : B.group ≤ F.kernel)
    (z : GeneratorCoset F.Fiber)

def pairedRequest (hb : j.cover.denominator ≤ B.group) (hB : B.group ≤ F.kernel)
    (z : GeneratorCoset F.Fiber) : Internal d :=
  F.numberedFiber.internal (F.pairedMap B) _ (F.pairedRels_eq B hB)
    (Wreath.product_class (B.enlarge hb).classBound (B.enlarge hb).classBound)
    _ _ (F.pairedInput_full B hB z) (F.pairedInput_full B hB F.diagonalCoset)

theorem paired_degree : (F.pairedRequest B hb hB z).degree = 2*j.degree :=
  (two_mul _).symm

theorem paired_compact : (F.pairedRequest B hb hB z).Compact :=
  F.numberedFiber.internal_compact _ _ _ _ _ _ _ _

theorem paired_size : (F.pairedRequest B hb hB z).measure ≤ (2*j.degree+2)^5 :=
  (F.pairedRequest B hb hB z).compressed_size (F.paired_compact B hb hB z)
    |>.trans (by rw [F.paired_degree])

theorem paired_order :
    Nat.card (F.pairedRequest B hb hB z).cover.denote ≤ Nat.card B.cover.denote ^ 2 := by
  refine (F.numberedFiber.internal_card (F.pairedMap B) _ _ _ _ _ _ _).trans ?_
  rw [Nat.card_prod,pow_two]

def pairedRecover (r : Option (GeneratorCoset F.numberedFiber.action.range)) :=
  F.numberedFiber.recover r

theorem paired_exact (r : (F.pairedRequest B hb hB z).Reply)
    (hr : (F.pairedRequest B hb hB z).Good r) :
    (GeneratorCoset.interpret (F.pairedRecover r)).solutions = F.pairedTarget B z :=
  (F.numberedFiber.internal_recover _ _ _ _ _ _ _ _ r hr).trans (F.pairedTarget_eq B hB z)

theorem paired_short (r : (F.pairedRequest B hb hB z).Reply)
    (hr : (F.pairedRequest B hb hB z).Good r) (y : GeneratorCoset F.Fiber)
    (hy : F.pairedRecover r = some y) : y.generators.length ≤ (2*j.degree)^2 :=
  (F.numberedFiber.internal_short _ _ _ _ _ _ _ _ r hr y hy).trans (by rw [two_mul])

end GI.Faithful.Ordinary.Frame
