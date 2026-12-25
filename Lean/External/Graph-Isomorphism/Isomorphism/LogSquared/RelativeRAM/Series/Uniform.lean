module

public import Isomorphism.LogSquared.RelativeRAM.Series.Origin

@[expose] public section

/-! # Reduction of all affine tables to a single layer of the recursive dialogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}

abbrev Policy (main : GI.CFSG) (r : Rates) :=
  ∀ (x : Fiber) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (hd : 5 ≤ x.X.d), Schedule (x := x) main he r hd

variable (policy : Policy main r)

def LayerRuns : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {q : β → Problem}, Known Δ q →
    ∀ u : ∀ i, Node (q i).x, Word Δ (fun i => (u i).input) →
    Plays Δ (fun i => Stack.script ((policy (q i).x (q i).he (q i).hd).calls (u i)))
      (fun i => (q i).x.result ((u i).solve main (q i).he r (q i).hd))

theorem uniform (localRun : LayerRuns policy) (k : Known Γ p) :
    Stack.Uniform Γ (fun i => (policy (p i).x (p i).he (p i).hd).rule) := by
  intro β Δ g inc input calls output h hw
  choose u hu hl hy using h
  rw [funext hl,funext hy]
  rw [funext hu] at hw
  exact localRun (k.pull inc) u hw

theorem linear (localRun : LayerRuns policy) : LinearRuns main r := by
  intro α Γ p k a
  let u := fun i => origin main (p i) (a i)
  exact Stack.replay (uniform policy localRun k) (initial k a main) (limit k a main)
    (Cap.fixed_power (visible k) 61) (fun i => (u i).fuel_le)
    (fun i => (policy (p i).x (p i).he (p i).hd).run (u i) (u i).fits)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
