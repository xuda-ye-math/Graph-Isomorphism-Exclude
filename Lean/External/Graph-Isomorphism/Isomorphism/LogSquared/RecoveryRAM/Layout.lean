module

public import Isomorphism.LogSquared.RecoveryRAM.Connected
public import Isomorphism.LogSquared.LinearRAM.Head

@[expose] public section

/-! # One choice of partition for all three table calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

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
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

inductive Side where
  | top
  | cell

namespace Side

def split (side : Side) {d s : ℕ} {G : Type} [Group G] (T : Numbered d s G) (m : ℕ) :
    Table.Local.Split T :=
  match side with
  | .top => (Equations.head T m).split
  | .cell => Table.Local.Split.allLocal T T.action T.injective le_rfl

theorem given (side : Side) {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (m : α → ℕ)
    (hn : Num Γ s) (hp : PermList Γ (fun i => (R i).gens.map (R i).action)) :
    GI.Quartic.OrdinaryRAM.TableLocal.Given Γ R (fun i => side.split (R i) (m i)) := by
  cases side with
  | top => exact LinearPlay.headGiven R m hn hp
  | cell => exact GI.Quartic.OrdinaryRAM.TableLocal.Given.allLocal R hn hp

end Side

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
