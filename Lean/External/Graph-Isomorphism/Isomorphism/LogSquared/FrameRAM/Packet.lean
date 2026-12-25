module

public import Isomorphism.LogSquared.FrameRAM.MeteredReady
public import Isomorphism.SingleExponential.Auxiliary.Central.Input

@[expose] public section

/-! # Canonical projective lifts for replaying a stored cyclic question -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
variable (a : Node) (h : 0 < a.B.n)
def scalars : Lifts.Ground where
  p := a.p
  F := a.F
  k := a.B.e
  e := a.B.field

def space : Lifts.Native (scalars a) where
  V := a.V
  space := a.v.q.space
  m := a.B.n
  basis := a.B.space

include h in
def model : Lifts.Input where
  K := scalars a
  x := space a
  positive := h
  v := Lifts.view a.act a.faithful
  ρ := a.v.q.task.action
  one := a.v.q.task.one

abbrev choice : GI.Auxiliary.SingleExponential.Model.Choice a.v.q.task.action :=
  (model a h).choice

def task : GI.Position.Batches.Context a.F a.H a.V a.C where
  action := (choice a h).action
  one := (choice a h).identity
  commutes := (choice a h).commute a.v.q.task.commutes

def replace : Node where
  p := a.p
  Y := a.Y
  z := a.z
  v := ⟨a.v.P,a.v.d,Unit,{ a.v.q with task := task a h,restore := fun _ => () }⟩
  B := ⟨a.B.e,a.B.m,a.B.n,a.B.field,a.B.coeff,a.B.space⟩
  degree := a.degree
  act := a.act
  faithful := a.faithful

theorem same : (replace a h).profile = a.profile := rfl

theorem mapped (U : Submodule a.F a.V) (g : a.H) :
    (task a h).action.subspaces.act U g = a.v.q.task.action.subspaces.act U g := by
  obtain ⟨c,hc⟩ := (choice a h).valid g
  have he : ∀ v, (task a h).action.act g v = (c : a.F) • a.operator g v := hc
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,U.smul_mem (c : a.F) hv,(map_smul (a.operator g) _ _).trans (he v).symm⟩
  rintro ⟨v,hv,rfl⟩
  refine ⟨_,U.smul_mem (↑c⁻¹ : a.F) hv,?_⟩
  change (task a h).action.act g _ = a.operator g v
  rw [he,map_smul,← mul_smul,Units.mul_inv,one_smul]

theorem preserves : (replace a h).solutions = a.solutions := by
  change mixedSet (task a h).action a.C a.left a.right = _
  erw [mixedSet_eq _ a.B.coeff (task a h).commutes,solutions,
    mixedSet_eq _ a.B.coeff a.v.q.task.commutes]
  exact Set.ext fun g => (congrArg (fun U => U = _) (mapped a h _ g)).to_iff
end Packet

end Node

end GI.LogSquared.FrameRAM
end
