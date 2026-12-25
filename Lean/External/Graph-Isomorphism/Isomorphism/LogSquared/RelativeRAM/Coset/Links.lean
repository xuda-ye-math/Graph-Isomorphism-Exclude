module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Above
public import Isomorphism.LogSquared.CosetRAM.Steps

@[expose] public section

/-! # Flatten a subgroup chain in the order in which the tower consumes it -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters

variable {T : Type} [Group T] {B V : ℕ} {S : Star.Node T}
variable {H : Type} [Group H] (D : Star.Listing T) (f : H →* T)
    (hv : Nat.card T ≤ V)

def frame (a : Link T) := Driver.frame (legend (a.low.above D a.high f a.le))

include hv in
theorem flatten (C : Star.Chain B S) :
    plan (Star.build D f hv C) = (links C).flatMap (frame D f) := by
  induction C with
  | full K h =>
    have e : (K.points D).length = 1 := by rw [Star.Node.count,h,Subgroup.index_top]
    have raw {n : ℕ} (ρ : RightAction H (Fin n)) (eq : n = 1) :
        plan (Star.rootOfOne (B := B) (V := V) ρ eq) = [] := by
      subst n
      rfl
    exact raw _ e
  | down h w up ih =>
    rw [Star.build,plan,links,List.flatMap_cons,ih]
    rfl

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
