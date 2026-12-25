module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Projection
public import Isomorphism.Enumeration.Chief.Columns.Motion

@[expose] public section

/-!
# The measured independent matrices are the requested mixed lifts

Each visible route gives one prime-field solution. The projective
comparison transfers that solution directly to the designated
generator of the mixed cell.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

open GI.Vector.Coordinates

namespace MixedMatrix

def indexed (x : Cell) (j : Fin x.D.ambient.length) : Iso x :=
  x.D.model.act (x.D.ambient.get j)

theorem wide_indexed {p d b k : ℕ} [Fact p.Prime] {P : Type}
    [Fintype P] [DecidableEq P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {C : GI.Vector.Affine.Frame.Coordinate.Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [Algebra (ZMod p) F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : GI.Vector.Affine.Frame.Coordinate.WideLabel A b)
    (e : Module.Basis (Fin k) (ZMod p) F) (u : DistinctWide D)
    (y : N.VectorPair) (g : C.labels.stabilizer i)
    (j : Fin (ofWide D e u y g).D.ambient.length) (w : D.layout.ambient)
    (hw : w = (ofWide D e u y g).D.ambient.get j) :
    indexed (ofWide D e u y g) j = mixedWreathAct D w := by
  subst w
  rfl

theorem induced (x : Cell) {U : Type} (q : U → x.V) (T : U → U)
    (j : Fin x.D.ambient.length) (B : Iso x) (hb : indexed x j = B)
    (h : ∃ c : x.Fˣ, ∀ y, q (T y) = (c : x.F) • B (q y)) :
    ∃ A : Iso x, (∀ y, q (T y) = A (q y)) ∧ Correct x j A := by
  subst B
  exact witness x q T j h

end MixedMatrix

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) (g : (z.atom r).group)
    (j : z.Index r g)

def indexed : z.LinearAt r := (z.atom r).cellAct (z.termAt r g j)

theorem indexed_eq :
    MixedMatrix.indexed (z.evalCell r g) j = z.indexed r g j :=
  MixedMatrix.wide_indexed (z.atom r).display z.C.scalarBasis (z.distinctLocal r) z.y g j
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
end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
