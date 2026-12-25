module

public import Isomorphism.Quartic.Affine.Principal.Interface

@[expose] public section

/-!
# Ordered completion of a principal chain

The terminal procedure may choose its own representatives and generator
order. Its exact reply is used throughout the caller. The charge counts
structural requests, while the implementation has a separate RAM bound.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.Tables GI.Faithful.Inflated

structure Ending (a i : ℕ) where
  finish : ∀ {p d N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d},
    M.Envelope i N → M.Chain a (d+2+Nat.clog 2 N) →
    ∀ v w : M.V, M.action.Simple → LinearAnswer M v w

namespace Ending

variable {a i : ℕ} (T : Ending a i)

def output (z : Final a i) :=
  Solvable.reply z.u (T.finish z.h z.C z.v z.w z.hs).answer

def Runs := Routine (fun z : Final a i => z.d) (fun z => z.cap) Final.input T.output

def Priced (b : ℕ) :=
  ∀ {p d N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    (h : M.Envelope i N) (C : M.Chain a (d+2+Nat.clog 2 N))
    (v w : M.V) (hs : M.action.Simple),
      (T.finish h C v w hs).charge ≤ projectedCap d N ^ b

def standard (a i : ℕ) (E : Short.Engine) : Ending a i where
  finish _ C v w hs := C.finish v w E hs

theorem runs_standard (E : Short.Engine) (h : Finishes a i E) :
    (standard a i E).Runs := h

end Ending
end GI.RAM.First.Quartic.Inflation.Affine.Principal
