module

public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Recover

@[expose] public section

/-!
# Observing one homogeneous coordinate through a separating prime-field space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Restore

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module


/-- A chart coordinate on the original stabilizer.  The basis of the
coordinate space is used by the semantic ratio, but never appears in a
packet.  The basis of the coefficient field does appear in the packet. -/
structure Task where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  C : Chart M
  i : Fin C.count
  x : M.VectorPair
  F : Type
  [field : Field F]
  [finite : Finite F]
  [dec : DecidableEq F]
  [alg : Algebra (ZMod p) F]
  k : ℕ
  B : Basis (Fin k) (ZMod p) F
  V : Type
  [group : AddCommGroup V]
  [module : Module F V]
  n : ℕ
  e : Basis (Fin n) F V
  A : C.Action i F V
  reply : Tables.Answer (C.labels.stabilizer i)
  valid : answers reply = A.lines (A.π x.source) (A.π x.target)

attribute [instance] Task.prime Task.fin Task.eq Task.field Task.finite Task.dec Task.alg
  Task.group Task.module

namespace Task

variable (z : Task)

abbrev H := z.C.labels.stabilizer z.i
abbrev act := z.u.comp z.H.subtype
abbrev left := z.A.π z.x.source
abbrev right := z.A.π z.x.target
abbrev samples := GI.FiniteAlgebra.Coordinates.fromBasis z.B
abbrev word (x : z.F) := Elimination.row z.samples.tests x
abbrev answer := (z.A.restore z.e z.B z.x z.reply z.valid).answer
abbrev Hit := z.A.Hit z.left z.right

/-- It is enough to observe the selected coordinate in an ambient space.
This avoids enumerating a tensor-product basis of the selected fiber. -/
structure Reading where
  U : Type
  [group : AddCommGroup U]
  [module : Module (ZMod z.p) U]
  coords : GI.FiniteAlgebra.Coordinates (ZMod z.p) U
  read : z.V → U
  injective : Function.Injective read
  line : z.F →ₗ[ZMod z.p] U
  apply : ∀ c, line c = read (c • z.left)

attribute [instance] Reading.group Reading.module

namespace Reading

variable {z} (r : z.Reading)

abbrev word (v : z.V) := Elimination.row r.coords.tests (r.read v)

theorem zero : r.read 0 = 0 := by simpa using (r.apply 0).symm

theorem mono (h : z.left ≠ 0) : Function.Injective r.line := by
  intro c d he
  rw [r.apply,r.apply] at he
  exact (smul_left_injective z.F h) (r.injective he)

end Reading
end Task

end GI.RAM.First.Quartic.Inflation.Affine.Restore
