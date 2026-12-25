module

public import Isomorphism.LogSquared.PowerRAM.Climb

@[expose] public section

/-! # Representing a stabilizer over the original root with just one sifting pass -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
variable (x : Fiber) {J : Type} [Group J] (D : Scope x.D.base J)

/-- The new scope inherits the local unsifted list. Its base computes
the same compressed list as the scope in the semantic recursion. -/
def nested : Fiber where
  toAtlas := x.toAtlas
  H := J
  D := { x.D.comp D with gens := D.gens, generated := D.generated }

theorem same_base : (nested x D).D.base = D.base := rfl

abbrev port := (SplitFrame.port x.h.fits).pull x.D.embed

theorem same_port : port (nested x D) = (port x).pull D.embed := rfl

variable {y : α → Fiber} {L : α → Type} [∀ i, Group (L i)]

theorem coordinates (k : Coordinates Γ y) (S : ∀ i, Scope (y i).D.base (L i)) :
    Coordinates Γ (fun i => nested (y i) (S i)) :=
  ⟨k.size,k.gens,k.split⟩

end GI.LogSquared.Wide.Wire.PowerPlay
end
