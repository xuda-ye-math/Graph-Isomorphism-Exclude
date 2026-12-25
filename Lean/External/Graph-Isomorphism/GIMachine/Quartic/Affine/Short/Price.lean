module

public import GIReduce.Vector.Affine.Assembly.Price
public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Quartic.Inflation.Scale

@[expose] public section

/-!
# Price of the short intersection at the inflated degree

An extra unit in the exponent covers all domains from zero upward.
The string solver uses the logarithmically enlarged parameter while
the bit bound is charged to the original quartic capacity.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (capacity ordinary_le)

variable {d N n b c : ℕ}

theorem price (i : ℕ) (E : Short.Engine) (he : E.algorithm.Priced c)
    (s t : GeneratorCoset (Perm n)) (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : n ≤ (Scales.mk (d + Nat.clog 2 N)).P ^ b) :
    (Short.run s t E).2 ≤ (capacity d i N)^Window.exponent b c 1 := by
  have hc : n ≤ ceiling (Inflated.degree d N) b :=
    hn.trans (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le
      (Inflated.scale d N).two_le_P) (Nat.le_succ _))
  have hw : (Inflated.scale d N).W ≤ capacity d i N :=
    (Inflated.single_bound (by omega : 2 ≤ N)).trans (ordinary_le hd i N)
  exact (Short.priced s t (Inflated.large hd N) hc E he).trans
    (Nat.pow_le_pow_left hw _)

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
