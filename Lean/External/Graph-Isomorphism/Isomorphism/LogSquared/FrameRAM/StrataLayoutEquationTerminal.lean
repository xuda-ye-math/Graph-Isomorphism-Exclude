module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationHomogeneousRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationDimensions

@[expose] public section

/-! # One extra coordinate is charged only on a nonzero space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.stop (a : ∀ i, (d i).silent) (b : ∀ i, (d i).still) :
    Session.Bill Γ s (fun i => (d i).n + 1) (fun i => (d i).fibre) := by
  constructor
  intro c w N U hn access bound f
  let t := fun i => (d i).piece.transit ((d i).scalar (a i) (b i))
  have eq (i : α) : (t i).m = (d i).n + 1 := (d i).call.dimension
  have pos (i : α) : 0 < (t i).m := (eq i).symm ▸ Nat.succ_pos _
  have size (i : α) : (t i).bases.m ≤ (t i).m^2 :=
    Nat.one_le_pow _ _ (pos i)
  have run := Transit.pay (t := t) h.source.joint h.input hn f access pos
    (fun i => (eq i).le.trans (bound i)) size (fun i => Node.Column.line (d i).call)
    (fun i => (d i).call.faithful)
  exact Response.change (Paid.widen run (fun i => (eq i).le)) (fun i => (d i).exact_call)

theorem Read.terminal (a : ∀ i, (d i).silent) (b : ∀ i, (d i).still) :
    Session.Bill Γ s (fun i => 2 * (d i).n) (fun i => (d i).fibre) := by
  apply Session.Bill.split (bit_isZero h.base.size)
  · let e := @Subtype.val α (fun i => (d i).n = 0)
    have j : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact (h.source.pull j).whole fun i => (d (e i)).zero i.property
  let e := @Subtype.val α (fun i => (d i).n ≠ 0)
  have j : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact ((h.pull j).stop (fun i => a (e i)) (fun i => b (e i))).widen
    fun i => by
      have k : 0 < (d (e i)).n := Nat.pos_of_ne_zero i.property
      change (d (e i)).n + 1 ≤ 2 * (d (e i)).n
      omega
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
