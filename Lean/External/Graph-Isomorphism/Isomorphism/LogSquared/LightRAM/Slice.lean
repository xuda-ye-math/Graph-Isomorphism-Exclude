module

public import Isomorphism.LogSquared.LightRAM.Task
public import Isomorphism.LogSquared.LightRAM.Branches
public import Isomorphism.SingleExponential.Auxiliary.Slice

@[expose] public section

/-! # Splitting the lifted request at its pure permutation subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra

structure Slice where
  b : RowCut
  cap : ℕ
  index : (b.x.N.A.pureSub b.I).index ≤ cap
  source : List b.x.N.V
  target : List b.x.N.V
  z : b.x.N.A.ambient

namespace Slice

variable (s : Slice)

abbrev H := s.b.x.N.A.pure s.b.I
abbrev K := s.b.x.N.A.pureSub s.b.I
abbrev check : s.b.M → Bool := Presentation.localTest s.b.I
theorem ok (g : s.b.M) : s.check g ↔ g ∈ s.K := Presentation.localTest_spec _ _
abbrev ambient := s.b.x.groupGenerators s.b.i
theorem top : listGroup s.ambient = ⊤ := s.b.x.N.R.batchList_top s.b.I
abbrev reps := tails s.K s.check s.ok s.ambient s.cap
abbrev residuals := smallGenerators s.K s.check s.ok s.ambient s.cap
abbrev inclusion : s.H →* s.b.M := Subgroup.inclusion (pure_le _ _)

theorem covers : Covers s.K s.reps :=
  (tails_spec _ _ _ _ _ s.top s.index).2

theorem count : s.reps.length ≤ s.cap :=
  (tails_spec _ _ _ _ _ s.top s.index).1

theorem unique :
    (s.reps.map ((cosets s.K).act (QuotientGroup.mk 1))).Nodup :=
  BudgetTest.tails_nodup _ _ _ _ _

theorem lengths : s.residuals.length ≤ s.cap * (2 * s.ambient.length) :=
  (smallGenerators_spec _ _ _ _ _ s.top s.index).2

theorem generates : listGroup (s.residuals.map s.b.M.subtype) = s.H := by
  rw [listGroup_map,show listGroup s.residuals = s.K from
    (smallGenerators_spec _ _ _ _ _ s.top s.index).1]
  change (s.H.comap s.b.M.subtype).map s.b.M.subtype = _
  rw [Subgroup.map_comap_eq,Subgroup.subtype_range]
  exact inf_eq_right.mpr (pure_le _ _)

abbrev gens := internalGenerators _ _ s.generates

theorem generated : listGroup s.gens = ⊤ := internalGenerators_top _ _ _

abbrev u := s.b.x.amb.comp s.H.subtype

theorem images : s.gens.map s.u = s.residuals.map s.b.f := by
  rw [gens,u,Prime.internal_map,List.map_map]
  rfl

abbrev full : Task where
  x := s.b.x
  H := s.b.M
  gens := s.ambient
  top := s.top
  X := Fin s.b.x.width
  domain := Positions.numbers _
  action := s.b.f
  faithful := s.b.x.local_faithful s.b.i
  rs := s.source
  ts := s.target
  z := s.z

abbrev request (r : s.b.M) : Task where
  x := s.b.x
  H := s.H
  gens := s.gens
  top := s.generated
  X := s.b.I
  domain := s.b.x.N.R.listedDomain s.b.I
  action := permutation s.b.x.N.A.action s.b.I
  faithful := permutation_injective _ _ s.b.x.N.A.ambient.subtype_injective
  rs := s.source
  ts := s.target
  z := r.val * s.z

theorem letters (r : s.b.M) : Fintype.card (s.request r).X = s.b.I.card :=
  Fintype.card_coe _

abbrev partition (t : GI.RAM.Auxiliary.SingleExponential.Job) (K Y : Type) [Group K] :=
  Split t.q K Y

abbrev endSpace : Module (ZMod s.b.x.B.p) (Module.End s.b.x.B.F s.b.x.N.V) :=
  s.full.endModule
abbrev algebra : Algebra (ZMod s.b.x.B.p) s.b.x.N.C := s.full.baseAlgebra
attribute [local instance] endSpace algebra
abbrev scalars : IsScalarTower (ZMod s.b.x.B.p) s.b.x.N.Cᵐᵒᵖ (Module.End s.b.x.B.F s.b.x.N.V) :=
  s.full.coeffTower

attribute [local instance] scalars

abbrev split : partition s.full.job s.H s.b.I where
  f := s.inclusion
  tails := s.reps
  coverage g := by
    obtain ⟨r,hr,hg⟩ := s.covers g
    exact ⟨r,hr,⟨(g*r⁻¹).val,hg⟩,inv_mul_cancel_right g r⟩
  child r := (s.request r).job.q
  spec r k := by
    rw [Task.job_solutions,Task.job_solutions,Task.correct,Task.correct]
    change s.b.x.N.D.aligns _ _ (k.val * (r.val * s.z)) ↔
      s.b.x.N.D.aligns _ _ (k.val * r.val * s.z)
    rw [mul_assoc]

end Slice

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
