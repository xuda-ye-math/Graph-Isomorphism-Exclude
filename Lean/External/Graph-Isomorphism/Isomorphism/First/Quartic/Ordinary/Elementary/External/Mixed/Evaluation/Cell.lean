module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Visible
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Evaluation

@[expose] public section

/-!
# The displayed data of a single prime-field evaluation test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


/-- The two vectors are already in the label space. The position group is
the common model of the ordinary and relative coordinate stabilizers. -/
structure Cell where
  p : ℕ
  d : ℕ
  ℓ : ℕ
  k : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finiteP : Fintype P]
  [decP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0} p P d
  C : Chart N
  i : Fin C.count
  F : Type
  [field : Field F]
  [algebra : Algebra (ZMod p) F]
  V : Type
  [groupV : AddCommGroup V]
  [moduleV : Module F V]
  X : Type
  [finiteX : Fintype X]
  [decX : DecidableEq X]
  G : Type
  [groupG : Group G]
  [finiteG : Finite G]
  [decG : DecidableEq G]
  ι : Type
  [decI : DecidableEq ι]
  Y : Layout G X ι
  A : C.Action i F V
  binding : Subgroup (C.labels.stabilizer i) := ⊤
  D : A.Formal binding Y ℓ
  e : Basis (Fin k) (ZMod p) F
  positive : 0 < ℓ
  distinct : ∀ x, (D.localList x).Nodup
  source : V
  target : V

namespace Cell

attribute [instance] prime finiteP decP field algebra groupV moduleV finiteX decX
  groupG finiteG decG decI

variable (x : Cell)

abbrev R := x.D.presentation
abbrev size := Fintype.card x.X
abbrev slot := Ordered.slot x.R.positionsDomain
abbrev points := x.R.domain.points.length

def order : Tables.Subset.Domain x.Y.Point where
  points := x.R.domain.points
  distinct := Order.positions x.Y x.D.positions x.D.localList x.D.distinct x.distinct
  full := x.R.domain.complete

abbrev v : x.Y.Point ≃ Fin x.points := Ordered.index x.order
abbrev amb := EqualizerRAM.ambient x.R x.v
abbrev act := EqualizerRAM.actual x.R x.v
abbrev anchors := EqualizerRAM.anchors x.R x.v
abbrev n := x.D.n
abbrev scalar (z : x.F) := Elimination.row (Coordinates.fromBasis x.e).tests z
abbrev coordinate (w : x.V) (j : Fin x.n) := x.scalar (x.D.basis.repr w j)
abbrev matrix (T : x.V ≃ₗ[x.F] x.V) (a j : Fin x.n) := x.coordinate (T (x.D.basis j)) a

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

