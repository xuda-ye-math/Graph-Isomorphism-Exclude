module

public import GIMachine.Quartic.Affine.Principal.Record
public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIReduce.Vector.Affine.Digit.Run

@[expose] public section

/-!
# Input and output of the residual digit solver

The parent packet and restriction record are retained through the
restarts. The target and subgroup change, while the original source
and permutation numbering are fixed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Faithful GI.RAM.Quartic

structure Case (i : ℕ) extends Descent.Leaf i where
  r : M.Restriction
  v : M.V
  T : r.Problem v
  short : T.gens.length ≤ Fintype.card P ^ 2

namespace Case

variable {i : ℕ} (z : Case i)

def argument :=
  Driver.frame (Principal.record z.u z.r) ++
    (Driver.frame (Elimination.row z.M.coords.tests z.v) ++
    (Driver.frame (Elimination.row z.M.coords.tests z.T.target) ++
    (Driver.frame ((Codec.permutation z.m).list.put (z.T.gens.map z.u)) ++ z.toLeaf.input)))

def output (E : GI.Vector.Affine.Short.Engine) := Solvable.reply z.u (z.T.run E z.hs).answer

end Case

def Runs (i : ℕ) (E : GI.Vector.Affine.Short.Engine) :=
  Descent.Routine (fun z : Case i => z.d) (fun z => z.cap)
    Case.argument (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Digit
