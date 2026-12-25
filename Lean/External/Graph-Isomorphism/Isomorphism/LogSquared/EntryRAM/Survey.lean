module

public import Isomorphism.LogSquared.EntryRAM.Simple
public import Isomorphism.LogSquared.LedgerRAM.Recorded
public import Isomorphism.LogSquared.Top.RelativePrincipal
public import Isomorphism.LogSquared.CentralRAM.Ordered

@[expose] public section

/-! # The principal stage of the same subframe -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.FiniteAlgebra.Transport
open GI.LogSquared.CentralRAM
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (Recorded)

structure SurveyJob (e : ℕ) (r : Rates) where
  x : WideEnd.Scene e
  p : Door x r
  solver : Motion.Solver x
  b : WideTraversal.Node solver.root
  simple : b.M.action.Simple
  limit : TerminalEntry.width x.size ^ 14 ≤ x.a.n
  room : Top.RelativeLeaf.room x.size ^ 14 ≤ x.a.n
  grid : Principal.size.eval (Scales.mk x.d).P x.size ≤ x.a.n
  covers : CoverFacts
  polar : PolarFacts

namespace SurveyJob
variable (z : SurveyJob e r)

abbrev port := z.x.a.port
abbrev M := z.b.M
abbrev n := z.x.size
abbrev act := z.b.act
abbrev den := z.solver.root.denominator
abbrev hd : z.x.d ≤ z.n := z.solver.root.hdn

/-- This exponent is internal to the existence of an affine envelope. The
scan accepts a varying exponent and never uses it to index a loop. -/
theorem envelope : z.M.Envelope z.M.bits z.n :=
  z.b.bounds.toEnvelope ((Nat.lt_two_pow_self (n := z.M.bits)).le.trans
    (Nat.pow_le_pow_left (by omega) z.M.bits))

def leaf : Leaf z.M.bits where
  d := z.x.d
  hd := z.x.hd
  N := z.n
  p := z.x.parent.p
  P := z.x.parent.P
  M := z.M
  m := Fintype.card z.x.parent.P
  u := z.act
  view := z.b.view
  x := z.b.x
  h := z.envelope
  hn := z.b.positive
  hs := z.simple

variable (main : GI.CFSG)

abbrev Z := Central.Survey.run main 0 z.M z.simple z.b.positive
abbrev Y := Central.Survey.last (z.Z main)
abbrev child := (z.Y main).child
abbrev i := Principal.child z.b.i (z.Y main)
abbrev sub := z.act.comp (z.Y main).embed
abbrev restricted := (z.Y main).bounds z.b.bounds
abbrev sources := z.b.sourced.child (z.Y main)
abbrev B := Top.RelativeLeaf.chief (z.p.tables main) (z.i main) (z.restricted main)
  (z.sources main) z.room z.covers main z.polar z.x.a.fee (z.Z main).series
abbrev principal := Top.RelativeLeaf.principal (z.p.tables main) z.b.i z.b.bounds z.b.sourced
  z.room z.covers main z.polar z.x.a.fee z.grid z.den z.hd 0 z.simple z.b.positive
abbrev trial : Trial e r := ⟨z.x,z.p,z.solver,z.b,z.simple,z.limit,_,_,z.principal main⟩

end SurveyJob

structure Known (Γ : Context α) (z : α → SurveyJob e r) : Prop where
  supply : Supply Γ (fun i => (z i).x)
  data : Affine.Data Γ (M := fun i => (z i).M) (fun i => (z i).act) (fun i => (z i).b.x)

namespace Known
variable {z : α → SurveyJob e r} (h : Known Γ z)
include h

theorem pull {f : β → α} (inc : Inclusion Γ Δ f) : Known Δ (fun i => z (f i)) :=
  ⟨h.supply.pull inc,h.data.pull f inc.port inc.value⟩

theorem reindex (f : β → α) : Known (Γ.reindex f) (fun i => z (f i)) :=
  h.pull ⟨id,fun _ _ => rfl⟩

theorem scans : ScanInput Γ (fun i => (z i).leaf) :=
  ⟨h.supply.shown.degree,h.supply.shown.scale,h.data⟩

theorem record (main : GI.CFSG) : Recorded Γ (fun i => (z i).act) (fun i => (z i).Y main) :=
  Survey.recordLedger main 0 h.scans

end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
