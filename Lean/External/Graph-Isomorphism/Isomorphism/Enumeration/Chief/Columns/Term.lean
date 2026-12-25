module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route
public import Isomorphism.Enumeration.Chief.Columns.Lifts

@[expose] public section

/-!
# Reading a generator in the ambient wreath product
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)
    (g : (z.atom r).group) (j : z.Index r g)

def termAt : (z.atom r).table.AmbientAt :=
  (z.evalCell r g).D.ambient.get j

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
