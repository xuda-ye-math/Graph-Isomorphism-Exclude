module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIReduce.LogSquared.Coordinates.LineRestore

@[expose] public section

/-!
# Scalar correction on a restricted domain with its original numbering
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Coordinates

/-- The line transporter uses the actual restricted group. Only the field
basis and separating readings are passed to the elimination routine. -/
structure Task where
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  H : Type
  [grp : Group H]
  [decH : DecidableEq H]
  Y : GI.Service.Domain H P
  m : ℕ
  act : H →* Perm m
  number : P ≃ Fin m
  order : Y.points.map number = List.finRange m
  numbered : number.permCongrHom.toMonoidHom.comp Y.ρ.toPerm = act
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
  ρ : GI.FiniteAlgebra.LinearRight F H V
  left : V
  right : V
  reply : Tables.Answer H
  valid : answers reply = LineCorrection.lines ρ left right

attribute [instance] Task.grp Task.decH Task.prime Task.fin Task.eq Task.field Task.finite Task.dec Task.alg
  Task.group Task.module

namespace Task

variable (z : Task)

abbrev samples := GI.FiniteAlgebra.Coordinates.fromBasis z.B
abbrev word (x : z.F) := Elimination.row z.samples.tests x
abbrev answer := (LineCorrection.restore z.ρ z.e z.Y z.B z.left z.right z.reply z.valid).answer
abbrev Hit := LineCorrection.Hit z.ρ z.left z.right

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

end GI.RAM.First.Quartic.Inflation.Affine.Correction
