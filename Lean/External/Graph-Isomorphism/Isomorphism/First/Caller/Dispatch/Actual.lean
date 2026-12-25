module

public import Isomorphism.First.Caller.Dispatch.Cell
public import Isomorphism.First.Caller.Align.Program
public import Isomorphism.First.Caller.Listed.Build
public import Isomorphism.First.Caller.Wreath.Assembly

@[expose] public section

/-!
# Exact cell resolution from one residual primitive block

The number of reserved registers and the image exponent are static.
The complete code below has no service for a table, a matching, a
listed image, a stabilizer or any short primitive layer.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Listed GI.Tables

def listing (deg : ℕ) : Block :=
  let d := deg+20
  let test := Block.loop (ListedBlock.test d)
    (.seq (.basic (pop d)) (First.Meet.engine d).code)
  let visit := Block.seq (.seq (.basic (.seq (fetch d) (ListedBlock.reset First.Seed.solver d)))
    test) (.basic (store d))
  let core := Block.seq (.basic (load deg))
    (.seq (.loop (.nonempty (32+d)) visit) (.basic (release deg)))
  .seq (.basic (ListedBlock.closed deg Pack.packer.program))
    (.seq core (.basic (ListedBlock.closed deg Merge.merger.program)))

theorem listing_code (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) :
    (ListedBlock.build deg k r hk).code = listing deg := rfl

def dispatch (deg a : ℕ) (service : Block) :=
  Cell.program align deg (Short.program deg)
    (Long.program First.Scan.routine a deg (listing deg) service)

variable {deg k a : ℕ} {r : Rates} {M : Orbits.Services r a}
    (hk : deg+25 ≤ k) (hm : ∀ d hd, (M d hd).Correct) (B : ResidualBlock deg k M)

def fromResidual : Cell deg k M :=
  Cell.build align (Short.build deg k r (by omega))
    (Long.build (ListedBlock.build deg k r hk) B hm)

theorem fromResidual_code :
    (fromResidual hk hm B).code = dispatch deg a B.code := rfl

end GI.Graph.FirstPlans.Frame.Layers
