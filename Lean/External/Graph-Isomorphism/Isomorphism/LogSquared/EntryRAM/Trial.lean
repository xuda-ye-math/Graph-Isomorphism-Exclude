module

public import Isomorphism.LogSquared.EntryRAM.Supply
public import Isomorphism.LogSquared.ProjectedRAM.Pair
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-! # A simple affine job viewed over its original cover -/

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

structure Trial (e : ℕ) (r : Rates) where
  scene : WideEnd.Scene e
  p : Door scene r
  solver : Motion.Solver scene
  b : WideTraversal.Node solver.root
  simple : b.M.action.Simple
  hc : TerminalEntry.width scene.size ^ 14 ≤ scene.a.n
  work : ℕ
  calls : ℕ
  B : Equations.Linear b.M scene.a.x.F scene.a.c scene.a.w scene.a.u work calls

namespace Trial
variable (z : Trial e r)

abbrev port := z.scene.a.port
abbrev N := z.b.M
abbrev x := z.b.x
abbrev s := Fintype.card z.scene.parent.P
abbrev fee := z.scene.a.fee
abbrev act := z.b.act
abbrev view := z.b.view
abbrev D := z.solver.root.denominator
abbrev T := presentation z.N
abbrev bounds := z.b.bounds
abbrev hd : z.scene.d ≤ z.scene.size := z.solver.root.hdn

theorem action_eq : z.T.action = z.act := z.view.numbered_eq

theorem same : z.T = (TerminalEntry.scope z.b.i).raw := by
  have h := z.action_eq
  have equal {a b : Numbered (z.scene.d+z.s) z.s z.N.G}
      (e : a.action = b.action) (f : a.gens = b.gens) : a = b := by
    cases a; cases b
    congr
  exact equal h rfl

abbrev stage : PairStage where
  port := z.port
  p := z.scene.parent.p
  s := z.s
  P := z.scene.parent.P
  N := z.N
  x := z.x
  act := z.act
  view := z.view
  work := z.work
  calls := z.calls
  B := z.B

abbrev reply := Solvable.reply z.act
abbrev compare (a b : z.N.V) := z.B.compare a b
abbrev solve (main : GI.CFSG) := (TerminalEntry.simpleCase z.D (z.p.tables main) z.fee main
  z.hd z.hc z.b.i z.x z.bounds z.simple z.B).body

def source (w : z.x.Seed) : Marked.Source where
  p := z.scene.parent.p
  d := z.port.d
  m := z.s
  P := z.scene.parent.P
  N := z.N
  act := z.act
  view := z.view
  x := z.x
  w := w

end Trial

structure Active (Γ : Context α) (z : α → Trial e r) : Prop where
  supply : Supply Γ (fun i => (z i).scene)
  data : Affine.Data Γ (M := fun i => (z i).N) (fun i => (z i).act) (fun i => (z i).x)
  pairs : Runs Γ (fun i => (z i).stage)

namespace Active
variable {z : α → Trial e r} (h : Active Γ z)
include h

theorem pull (f : β → α) (inc : Inclusion Γ Δ f) : Active Δ (fun i => z (f i)) :=
  ⟨h.supply.pull inc,h.data.pull f inc.port inc.value,fun j k => h.pairs (f ∘ j)
    ⟨k.port ∘ inc.port,fun t i => (k.value _ _).trans (inc.value t (j i))⟩⟩

theorem reindex (f : β → α) : Active (Γ.reindex f) (fun i => z (f i)) :=
  h.pull f ⟨id,fun _ _ => rfl⟩

theorem stage : PairData Γ (fun i => (z i).stage) :=
  ⟨h.data,fun i => (z i).scene.a.valid,h.pairs⟩

end Active

end GI.LogSquared.Wide.Wire.RelativeEntry
end
