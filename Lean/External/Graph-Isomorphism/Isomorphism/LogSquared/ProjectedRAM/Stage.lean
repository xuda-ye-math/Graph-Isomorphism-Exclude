module

public import Isomorphism.LogSquared.ProjectedRAM.Route

@[expose] public section

/-! # Nonzero comparisons shared by projected jobs and restrictions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic


structure PairStage where
  port : Sweep.Port
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P port.d
  x : GI.Vector.Affine.Job N
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  work : ℕ
  calls : ℕ
  B : Equations.Linear N port.F port.c port.w port.u work calls

attribute [instance] PairStage.prime PairStage.finite PairStage.eqP

namespace PairStage
variable (z : PairStage)

abbrev reply := Solvable.reply z.act
abbrev compare (a b : z.N.V) := z.B.compare a b
abbrev zero (a b : z.N.V) := a = 0 ∨ b = 0
abbrev row := Elimination.row z.N.coords.tests
def Valid := ∀ q, Wide.valid q (z.port.f q)

end PairStage

def Runs (Γ : Formula.Context α) (z : α → PairStage) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ q : ∀ i, (z (e i)).N.VectorPair,
    Word Δ (fun i => (z (e i)).row (q i).source) →
    Word Δ (fun i => (z (e i)).row (q i).target) →
    Plays Δ (fun i => (z (e i)).port.log ((z (e i)).B.run (q i)))
      (fun i => (z (e i)).reply ((z (e i)).port.output ((z (e i)).B.run (q i))))

structure PairData (Γ : Formula.Context α) (z : α → PairStage) : Prop where
  data : Affine.Data Γ (M := fun i => (z i).N) (fun i => (z i).act) (fun i => (z i).x)
  valid : ∀ i, (z i).Valid
  pairs : Runs Γ z

def Route.stage (z : Route) : PairStage where
  port := z.port
  p := z.p
  s := z.s
  P := Fin z.s
  N := z.N
  x := z.x
  act := z.T.action
  view := z.view
  work := z.work
  calls := z.calls
  B := z.B


end GI.LogSquared.Wide.Wire.ProjectedPlay
end
