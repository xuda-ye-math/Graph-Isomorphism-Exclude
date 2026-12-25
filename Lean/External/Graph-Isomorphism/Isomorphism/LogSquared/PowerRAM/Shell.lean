module

public import Isomorphism.LogSquared.PowerRAM.Window

@[expose] public section

/-! # The actual chain and row projection of a transitive outer problem -/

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
open GI.RAM.First.Quartic
structure Shell where
  x : Fiber
  n : ℕ
  m : ℕ
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  a : Fin m
  M : Cells x.H n
  E : ℕ
  P : Star.Plan (Factors.image x.D) ρ σ a (Wide.width x.X.d x.X.w) E

namespace Shell
variable (v : Shell)
abbrev cut (g : v.x.H) : Cut := ⟨v.x,v.n,v.m,v.ρ,v.σ,v.a,v.M,g⟩
abbrev whole (g : v.x.H) : Window := ⟨v.cut g,v.n,id⟩
abbrev D := Scope.stabilizer v.x.D.base v.σ v.a
abbrev y := nested v.x v.D
abbrev V := v.P.listing.elements.length
abbrev π := Star.toRows v.P.listing v.P.image v.P.row v.P.point v.P.transitive
  v.P.tree.last v.P.tree.stops
abbrev T := Star.build v.P.listing v.P.image v.P.listing.card v.P.tree.chain
abbrev degree := (v.P.tree.last.points v.P.listing).length
abbrev τ := v.P.tree.last.action v.P.listing v.P.image
abbrev CellsIn := Cells (v.σ.stabilizer v.a) v.n
variable (z : v.CellsIn)
abbrev start : State v.y v.V := ⟨_,v.τ,v.T,Star.leaves v.π z⟩
abbrev inner := Star.inner v.x.D.base (port v.x) [] (Factors.empty v.x.D) v.P z
abbrev sub := Relay.send v.x (v.inner z)

theorem run : v.sub z = (v.start z).solve := by rfl

end Shell

end GI.LogSquared.Wide.Wire.PowerPlay
end
