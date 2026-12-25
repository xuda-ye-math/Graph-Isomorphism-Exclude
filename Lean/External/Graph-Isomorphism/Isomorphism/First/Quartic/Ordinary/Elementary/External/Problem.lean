module

public import GITheory.FPT.Factors
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Shape
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Ports
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Dispatch
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Inputs

@[expose] public section

/-!
# A wide equation on the numbered top with its actual answers
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary
open GI.Vector.Homogeneous.Terminal.Nonprincipal

/-- All mathematical inputs to the decision, including the two alternatives.
Only the affine packet and the common port header are read by the machine. -/
structure Problem where
  s : Port
  main : GI.CFSG.Factors
  p : ℕ
  [prime : Fact p.Prime]
  m : ℕ
  M : GI.Vector.Affine.Frame.{0,0,0} p (Fin m) s.d
  x : GI.Vector.Affine.Job M
  u : M.G →* Perm m
  view : Affine.Descent.View M u
  hg : GammaHat s.d M.G
  hz : M.Bounds (s.j.single s.hd).measure
  ht : Nat.clog 2 (Nat.card M.G) ≤ s.F.topLog
  H : Matching.Support s.c s.r Available.extent s.j
  a : ℕ
  aut : Simple.ExceptionalAut.{0} s.d a
  hs : M.action.Simple
  hw : x.WideOrbit (cap s.j s.hd)
  A : M.VectorPair → s.Program M.Raw

attribute [instance] Problem.prime

namespace Problem

variable (b : Problem)

abbrev query : b.s.Program b.M.Raw :=
  Available.simple b.hg b.hz b.ht b.H b.s.T b.aut b.hs b.A b.x

abbrev log := b.s.trace b.query
abbrev reply := Jobs.response b.u (b.query.run b.s.f)
abbrev clean := b.s.valid b.query

abbrev pair (v : b.M.V) (hv : b.x.origin = some v) := Available.vectors b.x b.hw v hv
abbrev first (hn : b.x.origin = none) := b.x.first b.hs (b.x.origin_none hn)

theorem linear (v : b.M.V) (hv : b.x.origin = some v) :
    b.query = .charge (Available.scanFee b.x (b.x.screen (cap b.s.j b.s.hd) b.hs))
      (b.A (b.pair v hv)) :=
  Available.simple_linear b.hg b.hz b.ht b.H b.s.T b.aut b.hs b.A b.x b.hw v hv

variable (hn : b.x.origin = none)

theorem hit (y : b.x.Reply) (hy : (b.first hn).out = .inl y) :
    b.log = [] ∧ b.reply = Jobs.response b.u y.answer := by
  unfold log reply Port.trace
  rw [show b.query = _ from Available.simple_done b.hg b.hz b.ht b.H b.s.T b.aut b.hs
    b.A b.x b.hw hn y hy]
  exact ⟨rfl,rfl⟩

abbrev grid (w : b.x.Seed) := w.selectedTable b.hs (b.x.origin_none hn)
abbrev limits (w : b.x.Seed) :
    Table.Limits b.s.F b.s.c b.s.r (b.M.available b.hg) (b.grid hn w) :=
  Available.limits b.hg b.hz (w.selected_small b.hs (b.x.origin_none hn) b.hz)
    b.ht b.H

theorem seed (w : b.x.Seed) (hw : (b.first hn).out = .inr w) :
    b.query = .charge (Available.scanFee b.x (b.x.screen (cap b.s.j b.s.hd) b.hs))
      (.charge (OrbitSolver.directFee (b.s.j.single b.s.hd).measure)
        (Table.run b.s.T (b.limits hn w))) :=
  Available.simple_seed b.hg b.hz b.ht b.H b.s.T b.aut b.hs b.A b.x b.hw hn w hw

end Problem

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
