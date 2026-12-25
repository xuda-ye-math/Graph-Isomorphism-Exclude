module

public import GIMachine.First.Cap.Log
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Interpret
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Arms

@[expose] public section

/-!
# One family of top packets for the bounded replay compiler
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Replay {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (p : GI.Bound.Monomial) where
  x : Visit
  valid : x.b.clean
  rate : x.r = r
  actual : HEq x.T (T x.d x.hd)
  small : x.j.measure ≤ p.eval (Scales.mk x.d).P x.n

namespace Replay

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

variable {p : GI.Bound.Monomial}

def sample (u : Replay T p) : Layers.Source :=
  ⟨u.x.d,u.x.hd,topWord u.x.n u.x.q u.x.t,u.x.b.reply,u.x.b.log⟩

theorem plays (good : TableRAM.EnumerationComputes T Timing.work) (compute : PrincipalComputation T) :
    Cost.PlaysOn (fun u : Replay T p => u.sample) := by
  intro α Γ v hd _ hw input
  dsimp only [sample,topWord] at hd hw input ⊢
  let x := fun i => (v i).x
  have n : Num Γ (fun i => (x i).n) := input.headField.congr (fun _ => field_zero _ _)
  have packet : Word Γ (fun i => Affine.packet (x i).u (x i).t.job) :=
    (input.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _
  have source : ∃ w : α → ℕ, Num Γ w ∧ ∀ i, (x i).j.measure ≤ w i := by
    have hp := Timing.request_visible hd (fun i => (x i).hd) hw
    exact ⟨_, (Cap.fixed_power hp p.param).mul (Cap.fixed_power n p.size), fun i => (v i).small⟩
  have ready : Ready Γ T (fun i => (x i).port) :=
    ⟨hd,hw,n.put,fun i => (v i).rate,fun i => (v i).actual,source⟩
  exact Visit.play good compute x ⟨ready,Affine.Data.read packet,fun i => (v i).valid⟩

end Replay

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
