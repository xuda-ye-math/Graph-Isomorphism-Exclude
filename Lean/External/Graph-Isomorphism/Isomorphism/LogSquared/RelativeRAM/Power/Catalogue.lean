module

public import Isomorphism.LogSquared.RelativeRAM.Power.Listed

@[expose] public section

/-! # The specific sites installed by the nonalternating catalogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open Star.Flags.Parts
variable (x : Fiber) {n k : ℕ} (ρ : RightAction x.H (Fin n))
    {τ : RightAction x.H (Fin k)} (F : Star.Flags.Parts τ)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : GI.CFSG) (hc : F.Copies ρ T) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)

variable (hf : x.denote.ker ≤ τ.toPerm.ker) (hr : x.denote.ker ≤ ρ.toPerm.ker)

def catalogue (hf : x.denote.ker ≤ τ.toPerm.ker) (hr : x.denote.ker ≤ ρ.toPerm.ker) : Diagram := by
  let h := port x
  have low : 1 ≤ Wide.width x.X.d x.X.w :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  have big := (le_max_left _ _).trans he
  let more := F.catalogueTrees ρ x.D.base h hc ha hf hr he (le_refl 40008)
  let t := F.makeTrees ρ x.D.base h.classBound main hf hr low
    (degree_power x.X.d big) (F.genuine ρ hc ha) more
  exact ⟨x,n,k,ρ,τ,F,F.power_width ρ hc hn ht,ht,(n+2)^40008,
    (n+2)^(CFSG.Scale.outerPower+1),F.install ρ x.D.base main (F.genuine ρ hc ha)
      low (leaf_power n (by decide : 1 ≤ 40008)) le_rfl t,hf,hr⟩

theorem catalogue_send (z : Cells x.H n) :
    (catalogue x ρ F main hc ha hn ht he hf hr).send z =
      VisibleTable.power x.D x.h ρ x.hi hf hr F main hc ha hn ht le_rfl he (le_refl 40008) z := by
  unfold VisibleTable.power Star.Flags.Parts.cataloguePower Star.Flags.Parts.runPower
    Star.Flags.Parts.matchPower Diagram.send Diagram.listed Relay.send catalogue
  rfl

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
