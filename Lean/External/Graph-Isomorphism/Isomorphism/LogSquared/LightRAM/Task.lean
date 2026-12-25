module

public import Isomorphism.LogSquared.LightRAM.Orbit
public import Isomorphism.SingleExponential.Auxiliary.Task

@[expose] public section

/-! # A single pure subgroup query, including its exact restriction of scalars -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra GI.Auxiliary.SingleExponential

structure Task where
  x : Job
  H : Subgroup x.N.A.ambient
  gens : List H
  top : listGroup gens = ⊤
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  domain : Tables.Subset.Domain X
  action : H →* Equiv.Perm X
  faithful : Function.Injective action
  rs : List x.N.V
  ts : List x.N.V
  z : x.N.A.ambient

namespace Task

attribute [instance] letters decX

variable (b : Task)

abbrev back := (b.x.N.D.action.act b.z).symm

def input : GI.Auxiliary.Input b.x.B.F b.H b.X b.x.N.V b.x.N.C where
  letters := b.domain
  action := b.action
  faithful := b.faithful
  gens := b.gens
  top := b.top
  D := b.x.N.D.pull b.H.subtype
  m := b.x.N.m
  n := b.x.N.n
  a := b.x.N.a
  b := b.x.N.b
  source := b.rs
  target := b.ts.map b.back

theorem correct : b.input.solutions = b.x.N.D.alignSet b.H
    (rowSpan b.x.B.F b.rs) (rowSpan b.x.B.F b.ts) b.z := by
  ext g
  change b.x.N.D.aligns _ (rowSpan b.x.B.F (b.ts.map b.back.toLinearMap)) g.val ↔
    b.x.N.D.aligns _ _ (g.val * b.z)
  rw [rowSpan_map]
  exact (b.x.N.D.tail_iff _ _ _ _).symm

abbrev u := b.x.amb.comp b.H.subtype

theorem injective : Function.Injective b.u :=
  (EqualizerRAM.ambient_faithful b.x.N.R b.x.B.v).comp b.H.subtype_injective

open GI.LogSquared.Positions.Mixed Module

abbrev baseAlgebra : Algebra (ZMod b.x.B.p) b.x.N.C :=
  Algebra.compHom _ (algebraMap (ZMod b.x.B.p) b.x.B.F)
attribute [local instance] baseAlgebra

abbrev algebraTower : IsScalarTower (ZMod b.x.B.p) b.x.B.F b.x.N.C :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
abbrev endModule : Module (ZMod b.x.B.p) (End b.x.B.F b.x.N.V) :=
  Module.compHom _ (algebraMap (ZMod b.x.B.p) b.x.B.F)
attribute [local instance] algebraTower endModule
abbrev endTower : IsScalarTower (ZMod b.x.B.p) b.x.B.F (End b.x.B.F b.x.N.V) :=
  IsScalarTower.of_compHom _ _ _
abbrev coeffTower : IsScalarTower (ZMod b.x.B.p) b.x.N.Cᵐᵒᵖ (End b.x.B.F b.x.N.V) :=
  ⟨fun k c T => smul_assoc (algebraMap (ZMod b.x.B.p) b.x.B.F k) c T⟩
attribute [local instance] endTower coeffTower

abbrev primeInput := SpanField.convert (ZMod b.x.B.p) b.x.B.e b.input

theorem solutions : b.primeInput.solutions = b.input.solutions :=
  SpanField.convert_exact _ _ _

abbrev job : GI.RAM.Auxiliary.SingleExponential.Job :=
  let := b.x.N.A.ambientEq
  { p := b.x.B.p
    G := b.H
    X := b.X
    V := Module.End b.x.B.F b.x.N.V
    C := b.x.N.C
    q := b.primeInput
    n := b.x.width
    u := b.u
    faithful := b.injective }

theorem job_solutions : b.job.q.solutions = b.input.solutions :=
  b.solutions

end Task

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
