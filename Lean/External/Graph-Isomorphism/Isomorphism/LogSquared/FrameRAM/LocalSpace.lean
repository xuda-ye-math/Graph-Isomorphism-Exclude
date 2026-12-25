module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualTransfer
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixAccess

@[expose] public section

/-! # Finite charts for the inherited linear action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
/-- A single projected group and one of its inherited representations.
The listed vectors supply coordinates independently of a choice of basis. -/
structure Space where
  G : Type
  [group : Group G]
  F : Type
  [field : Field F]
  [finite : Finite F]
  V : Type
  [add : AddCommGroup V]
  [modF : Module F V]
  act : G →* (V ≃ₗ[F] V)
  labels : CoverTable G
  vectors : CoverTable V

attribute [instance] Space.group Space.field Space.finite Space.add Space.modF

namespace Space

instance (a : Space) : Finite a.G :=
  Finite.of_injective _ (RegularOrder.number a.labels).injective

instance (a : Space) : Finite a.V :=
  Finite.of_injective _ (RegularOrder.number a.vectors).injective

abbrev degree (a : Space) := a.vectors.rows.length
abbrev order (a : Space) := a.labels.rows.length
abbrev column (a : Space) := Roster.rank a.vectors
abbrev label (a : Space) := Roster.rank a.labels
def onLine (a : Space) (x y : a.V) := ∃ c : a.F, c • x = y

end Space

abbrev Column (Γ : Formula.Context α) {a : α → Space} (x : ∀ i, (a i).V) :=
  Num Γ (fun i => (a i).column (x i))

abbrev Label (Γ : Formula.Context α) {a : α → Space} (x : ∀ i, (a i).G) :=
  Num Γ (fun i => (a i).label (x i))

structure Read (Γ : Formula.Context α) (a : α → Space) : Prop where
  order : Num Γ (fun i => (a i).order)
  degree : Num Γ (fun i => (a i).degree)
  product : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y z : ∀ i, (a (e i)).G, Label Δ x → Label Δ y → Label Δ z →
      Num Δ (fun i => bit (x i * y i = z i))
  plus : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y z : ∀ i, (a (e i)).V, Column Δ x → Column Δ y → Column Δ z →
      Num Δ (fun i => bit (x i + y i = z i))
  line : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ i, (a (e i)).V, Column Δ x → Column Δ y →
      Num Δ (fun i => bit ((a (e i)).onLine (x i) (y i)))
  image : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (a (e i)).G, Label Δ g →
    ∀ x y : ∀ i, (a (e i)).V, Column Δ x → Column Δ y →
      Num Δ (fun i => bit ((a (e i)).act (g i) (x i) = y i))
end Local

end Node

end GI.LogSquared.FrameRAM
end
