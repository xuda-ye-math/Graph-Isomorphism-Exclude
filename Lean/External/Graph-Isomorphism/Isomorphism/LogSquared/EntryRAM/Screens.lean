module

public import Isomorphism.LogSquared.EntryRAM.Principal

@[expose] public section

/-! # A single uniform family of screens for the descent -/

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

/-- The same table service is used at every simple node. -/
structure Basis (x : WideEnd.Scene e) (r : Rates) where
  p : Door x r
  limit : TerminalEntry.width x.size ^ 14 ≤ x.a.n
  room : Top.RelativeLeaf.room x.size ^ 14 ≤ x.a.n
  grid : Principal.size.eval (Scales.mk x.d).P x.size ≤ x.a.n
  covers : CoverFacts
  polar : PolarFacts
  work : ℕ
  calls : ℕ
  hw : Top.RelativeLeaf.principalWork x.size x.d x.a.fee p.work ≤ work
  hq : x.size ^ 13 * p.calls ≤ calls

def Basis.job {x : WideEnd.Scene e} (a : Basis x r) (s : Motion.Solver x)
    (b : WideTraversal.Node s.root) (hs : b.M.action.Simple) : SurveyJob e r :=
  ⟨x,a.p,s,b,hs,a.limit,a.room,a.grid,a.covers,a.polar⟩

def Trial.increase (z : Trial e r) {u v : ℕ}
    (hw : z.work ≤ u) (hq : z.calls ≤ v) : Trial e r :=
  ⟨z.scene,z.p,z.solver,z.b,z.simple,z.hc,u,v,VectorRoute.raise z.B hw hq⟩

theorem Active.increase {z : α → Trial e r} (h : Active Γ z)
    {u v : α → ℕ} (hw : ∀ i, (z i).work ≤ u i) (hq : ∀ i, (z i).calls ≤ v i) :
    Active Γ (fun i => (z i).increase (hw i) (hq i)) :=
  ⟨h.supply,h.data,fun f hf q hs ht => h.pairs f hf q hs ht⟩

/-- The proof of cost changes when the caller reserves a larger budget.
The actual pair program and all its replies are unchanged. -/
def Basis.reserved {x : WideEnd.Scene e} (a : Basis x r) (s : Motion.Solver x)
    (b : WideTraversal.Node s.root) (hs : b.M.action.Simple) (main : GI.CFSG) : Trial e r :=
  ((a.job s b hs).trial main).increase a.hw a.hq

def accepted (main : GI.CFSG) (r : Rates) (w : ℕ) : Motion.Satisfies e := fun x s =>
  x.a.w = w ∧ x.a.n = Origin.size x.a.x.j w w ∧
  ∃ a : Basis x r, ∀ (b : WideTraversal.Node s.root) (hs : b.M.action.Simple),
    (b.screen hs).body = (a.reserved s b hs main).solve main

theorem screens (main : GI.CFSG) (r : Rates) (w : ℕ) (f : Renders) :
    Motion.Screens (e := e) (accepted main r w) := by
  intro α Γ x shown input hn _ s ok
  have cap := Cap.fixed_power (shown.degree.add (Num.const Γ 2)) (w+2)
  have width := Cap.fixed_power (shown.degree.add (Num.const Γ 2)) (w+1)
  have g : Supply Γ x := by
    refine ⟨shown,input,hn,width.congr ?_,(cap.mul (Cap.fixed_power shown.measure (w+2))).congr ?_⟩
    · intro i
      unfold Wide.width
      rw [(ok i).1]
    · intro i
      rw [(ok i).2.1]
      rfl
  choose a eq using fun i => (ok i).2.2
  intro β Δ u inc b hs word
  let z := fun i => (a (u i)).job (s (u i)) (b i) (hs i)
  have h : Known Δ z := ⟨g.pull inc,Affine.Data.read (M := fun i => (b i).M)
    (u := fun i => (b i).act) (x := fun i => (b i).x) word⟩
  have widened := (h.active main f).increase
    (u := fun i => (a (u i)).work) (v := fun i => (a (u i)).calls)
    (fun i => (a (u i)).hw) (fun i => (a (u i)).hq)
  apply (widened.solve main).congr
  · exact fun i => congrArg (s (u i)).root.log (eq (u i) (b i) (hs i)).symm
  exact fun i => congrArg (Solvable.reply (b i).act)
    (congrArg (Query.run (s (u i)).root.respond) (eq (u i) (b i) (hs i)).symm)

end GI.LogSquared.Wide.Wire.RelativeEntry
end
