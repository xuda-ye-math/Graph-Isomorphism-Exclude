module

public import GIMachine.Quartic.Affine.Advance.Code
public import GIMachine.Quartic.Affine.Descent.Problem

@[expose] public section

/-!
# The two nonterminal outcomes of a principal layer search

Both procedures retain the original frame as a suffix. This lets a
caller reuse the same visible numbering and the same test rows during
the whole descent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

structure AbelianCase (i : ℕ) extends Descent.Leaf i where
  K : M.NormalNode
  L : M.AbelianLayer K

structure PerfectCase (i : ℕ) extends Descent.Leaf i where
  K : M.NormalNode
  L : M.PerfectLayer K

variable {i : ℕ}

def AbelianCase.argument (z : AbelianCase i) :=
  Driver.frame (gens z.u z.K) ++
    (Driver.frame (layerCode z.u (.abelian z.L)) ++ z.toLeaf.input)

def PerfectCase.argument (z : PerfectCase i) :=
  Driver.frame (gens z.u z.K) ++
    (Driver.frame (layerCode z.u (.perfect z.L)) ++ z.toLeaf.input)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
