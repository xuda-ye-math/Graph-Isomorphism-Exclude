module

public import Isomorphism.LogSquared.FactorRAM.Origin

@[expose] public section

/-! # Lifting any natural permutation to the actual seed subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

namespace Chart
variable (c : Chart z t)


abbrev hom := c.e.toMonoidHom.comp (Factors.projection (seed z t))

abbrev lift (u : Alt c.m) := (Display.input (part z t) (seed z t)).D.lift
  (Small.target c.m).D (c.hom z t) (seed z t).groupGens u

theorem section_eq (u : Alt c.m) : c.hom z t (c.lift z t u) = u :=
  Service.Domain.lift_eq _ _ _ _ (inside_generates _ _ (seed z t).generated)
    (c.e.surjective.comp (Factors.seed_onto (seed z t))) u

theorem labels : (seed z t).groupGens.map ((Small.target c.m).act.comp (c.hom z t)) =
    (seed z t).generators.map (fun g => (c.e g).val) := by
  symm
  rw [← GI.RAM.First.Affine.Chart.Seed.sectionGenerators_map (part z t) (seed z t),List.map_map]
  exact List.map_congr_left fun g _ => (Small.target_act (c.hom z t g)).symm

end Chart
end Work

end GI.LogSquared.Wide.Wire.FactorPlay
end
