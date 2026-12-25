module

public import GIMachine.Quartic.Affine.Principal.Wire
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Branches

@[expose] public section

/-!
# The last step of the principal branch

The restriction record always refers to the original frame. The
packed quotient is read on its restricted cover, using the original
permutation numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent

structure Final (a i : ℕ) extends LinearCase i where
  C : M.Chain a (d+2+Nat.clog 2 N)

namespace Final

variable {a i : ℕ} (z : Final a i)

def input := Driver.frame (chainCode z.u z.C) ++ z.toLinearCase.packet

def output (E : Short.Engine) :=
  Solvable.reply z.u (z.C.finish z.v z.w E z.hs).answer

end Final

def Finishes (a i : ℕ) (E : Short.Engine) :=
  Routine (fun z : Final a i => z.d) (fun z => z.cap)
    Final.input (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
