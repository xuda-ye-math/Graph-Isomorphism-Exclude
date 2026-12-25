module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Ticket

@[expose] public section

/-!
# Paying for a split and a dependent quotient call

A successful lower response has at most the square of the numbered
permutation degree many generators. This pays for restricting the
quotient before applying the induction hypothesis. If the first
answer is absent, the same estimate works without an upper trace.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost
open Solvable.Control (forward price bound room short_bound compressed)

open GI.FiniteAlgebra.Dispatch (Rows Result)

namespace Ticket

theorem divide {X : Job} {c : Capacity X.P} {h b D : ℕ}
    (fit : Reserve X c (h+1)) (hb : 0 < b) (hd : X.N.dimension ≤ D)
    (i : ℕ) (body : Bits) (size : (tag i body).length ≤ (bound X.toFrame c)^20)
    (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) (j : ℕ) (hj : j ≤ 2)
    (header : Bits) (hh : header.length ≤ (bound X.toFrame c)^16)
    (a d : ℕ) (pay : a+d ≤ b)
    (low : ∀ A : C.lower.Section, ∀ y : Rows A.frame, Result y.solutions (Rows.extraCost D) a)
    (upper : ∀ A : C.upper.Section, ∀ y : Rows A.frame, Result y.solutions (Rows.extraCost D) d)
    (accept : valid (prepend i (forward body (split X C j header)
      (result X.toFrame (Split.splitAnswer X C hd a d low upper)))))
    (tl : Ticket (X.lower C) c (price h a) (tag j (X.lower C).packet)
      (Split.lowerAnswer X C a low).answer)
    (th : ∀ v, Reserve (X.second C v) c h →
      Ticket (X.second C v) c (price h d) (header ++ (X.second C v).packet)
        (Split.upperAnswer X C d upper v).answer) :
    Ticket X c (price (h+1) b) (tag i body)
      (Solvable.Control.short X.toFrame (Split.splitAnswer X C hd a d low upper)) := by
  let r := Split.splitAnswer X C hd a d low upper
  have sm := Scale.reply_size (F := X.toFrame) fit.fit _ (short_bound X.toFrame r)
  have small (v : GeneratorCoset X.N.G) (he : (Split.lowerAnswer X C a low).answer = some v) :=
    th v ((fit.second C v (tl.short v he)).weaken (Nat.le_succ _))
  have t := Split.trace (room := room X.toFrame c) (i := price h a) (k := price h d)
    X C hd a d low upper j header
    (SizeBound.split fit C hc j hj header
      (GI.Tables.Size.up (Scale.two X.p c.b c.g) hh (by decide)))
    (Scale.done _ _ _ _ sm)
    (fun v he => SizeBound.join fit C hc v.rep _ (small v he).small)
    tl.trace (fun v he => (small v he).trace)
  exact enter (X := X) fit accept size (short_bound X.toFrame r) t
    (Solvable.Control.price.split h hb pay)

end Ticket

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
