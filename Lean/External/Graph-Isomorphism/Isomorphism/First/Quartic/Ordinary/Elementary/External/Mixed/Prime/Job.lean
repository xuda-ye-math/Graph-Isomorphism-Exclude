module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Return
public import GIMachine.Quartic.Elimination.Data

@[expose] public section

/-!
# The prime-field specialization of the local recursion
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

/-- The coefficient field of an evaluation test is the prime field.
The original endomorphism field is used outside this recursion. -/
structure Base where
  G : Type
  [groupG : Group G]
  [decG : DecidableEq G]
  [finiteG : Finite G]
  ι : Type
  [decLabels : DecidableEq ι]
  P : Type
  [points : Fintype P]
  [decPoints : DecidableEq P]
  p : ℕ
  [prime : Fact p.Prime]
  b : ℕ
  v : P ≃ Fin b
  s : ℕ
  ℓ : ℕ
  positive : 0 < ℓ
  policy : Local.Policy ι P s ℓ := none

namespace Base

attribute [instance] groupG decG finiteG decLabels points decPoints prime

variable (B : Base)

abbrev t := B.ℓ + height B.s

abbrev e := Basis.singleton (Fin 1) (ZMod B.p)

theorem e_one (j : Fin 1) : B.e j = 1 := by simp [e]

def setup : Local.Setup where
  G := B.G
  ι := B.ι
  P := B.P
  F := ZMod B.p
  p := B.p
  k := 1
  e := B.e
  b := B.b
  v := B.v
  s := B.s
  ℓ := B.ℓ
  positive := B.positive
  policy := B.policy

end Base

structure Job where
  B : Base
  z : BoundedNode.{0} B.G B.ι B.P (ZMod B.p) B.t

namespace Job

variable (x : Job)

abbrev a : Local.Task := ⟨x.B.setup,x.z⟩
abbrev N := x.z.val
abbrev act := x.a.act
abbrev amb := EqualizerRAM.ambient x.N.R x.B.v
abbrev b := x.N.b
abbrev r := Coordinates.fromBasis x.b
abbrev row (u : x.N.V) := Elimination.row x.r.tests u
abbrev rows (us : List x.N.V) := Elimination.rows x.r.tests us
abbrev coefficient (j : Fin x.N.m) (k : Fin x.N.n) :=
  MulOpposite.op (x.N.a j) • x.b k
abbrev action (g : x.N.A.ambient) (k : Fin x.N.n) :=
  x.N.D.action.act g (x.b k)

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

