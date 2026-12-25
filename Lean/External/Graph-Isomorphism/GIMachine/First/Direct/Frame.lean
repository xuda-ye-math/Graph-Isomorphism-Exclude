module

public import GIMachine.First.Direct.Access
public import GIMachine.First.Affine.Chart.Letters.Frame

@[expose] public section

/-!
# The natural-letter frame of a large simple component

The order cutoff excludes the numbered branch. The three-cycle
witness is the one found by the priced search, independently of
the rate at which its work is charged.
-/

noncomputable section

namespace GI.RAM.First.Direct

open GI.Tables GI.Tables.Fixed.Joint

variable {H : Type} [Group H] {d s a : ℕ} {x : Section d s H}
    (w : x.Seed) (hd : 5 ≤ d) (bound : Simple.ExceptionalOrder.{0} d a)
    (hl : ¬ w.order ≤ (Scales.mk d).P ^ Simple.sparseExponent a 0)

def frame : Affine.Chart.Letters.Frame where
  s := s
  d := d
  A := w.K
  T := w.T
  eqT := w.equality
  p := w.byOrder hd bound (Nat.lt_of_not_ge hl)
  hit := (w.byOrder hd bound (Nat.lt_of_not_ge hl)).search.hit

def natural : LettersFactor x :=
  let z := (frame w hd bound hl).z
  w.letters (le_trans (by decide : 7 ≤ 9) z.size.1) z.recognize

end GI.RAM.First.Direct
