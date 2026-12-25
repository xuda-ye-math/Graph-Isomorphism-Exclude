module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Point

@[expose] public section

/-!
# The weighted mixed cell at a reached row and coset
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Module GI.Vector.Affine.Frame.Coordinate

def DistinctWide {p d b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {C : GI.Vector.Affine.Frame.Coordinate.Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : WideLabel A b) : Prop := ∀ j, (D.formal.localList j).Nodup

def ofWide {p d b k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {C : GI.Vector.Affine.Frame.Coordinate.Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [Algebra (ZMod p) F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : WideLabel A b)
    (e : Basis (Fin k) (ZMod p) F) (u : ∀ j, (D.formal.localList j).Nodup)
    (y : N.VectorPair) (g : C.labels.stabilizer i) : Cell where
  p := p
  d := d
  ℓ := adaptiveWidth d N.dimension
  k := k
  P := P
  N := N
  C := C
  i := i
  F := F
  V := V
  X := D.X
  G := D.G
  ι := D.colors
  Y := D.layout
  A := A
  binding := D.K
  D := D.formal
  e := e
  positive := (vectorLimit_pos d).trans_le (adaptive_limit _ _)
  distinct := u
  source := A.π y.source
  target := A.ρ.act g⁻¹ (A.π y.target)

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

theorem distinctLocal : DistinctWide (z.atom r).display := by
  intro j
  let : DecidableEq (z.atom r).display.G := (z.atom r).display.dec
  exact List.nodup_dedup _

def evalCell (g : (z.atom r).group) : Cell :=
  ofWide (z.atom r).display z.C.scalarBasis (z.distinctLocal r) z.y g

abbrev rate := adaptive d z.M.dimension

theorem admissible (g : (z.atom r).group) : Admissible (z.evalCell r g) z.rate :=
  ⟨z.hd.trans (adaptive_ge d _),(z.atom r).display.degree z.hd,le_rfl,
    adaptive_gamma ((z.atom r).display.relativeBound (z.atom r).display_respects).gamma⟩

theorem eval_eq (g : (z.atom r).group) :
    (z.admissible r g).test.answer = (z.branch r g).answer := rfl

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
