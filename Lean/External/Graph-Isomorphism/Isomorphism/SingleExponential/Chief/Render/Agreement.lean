module

public import Isomorphism.SingleExponential.Chief.Render.Independent
public import Isomorphism.Enumeration.Chief.Columns.Agreement

@[expose] public section

/-!
# The measured independent matrices are the requested mixed lifts

Each visible route gives one prime-field solution. The projective
comparison transfers that solution directly to the designated
generator of the mixed cell.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

open GI.Vector.Coordinates

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) (g : (z.atom r).group)
    (j : z.Index r g)

def indexed : z.LinearAt r := (z.atom r).cellAct (z.termAt r g j)

theorem indexed_eq :
    MixedMatrix.indexed (z.evalCell r g) j = z.indexed r g j :=
  MixedMatrix.wide_indexed (z.atom r).shortDisplay z.C.scalarBasis (z.distinctLocal r) z.y g j
    (z.termAt r g j) rfl

theorem projected (h : (z.atom r).Routing (z.termAt r g j)) :
    ∃ c : z.M.powerBase.Kˣ, ∀ v,
      (z.atom r).columns.q (z.independentAt r (z.termAt r g j) h v) =
        (c : z.M.powerBase.K) • z.indexed r g j ((z.atom r).columns.q v) :=
  h.solution (z.C.independentMatrix h.route) (z.C.independentMatrix_solves h.route)
    (z.C.independentMatrix_nonzero h.route)

theorem agrees (h : (z.atom r).Routing (z.termAt r g j)) :
    z.Agrees r g j (z.independentAt r (z.termAt r g j) h) :=
  MixedMatrix.induced (z.evalCell r g) (z.atom r).columns.q
    (z.independentAt r (z.termAt r g j) h) j (z.indexed r g j) (z.indexed_eq r g j)
    (z.projected r g j h)

end Point
end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

end
