module

public import Isomorphism.LogSquared.RecoveryRAM.Layout

@[expose] public section

/-! # Reading both canonical table presentations from the affine action -/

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

namespace Side

theorem ready (side : Side) {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (S : ∀ i, Table.Local.Split (R i))
    (m : α → ℕ) (he : ∀ i, S i = side.split (R i) (m i))
    (hn : Num Γ s) (hp : PermList Γ (fun i => (R i).gens.map (R i).action)) :
    GI.Quartic.OrdinaryRAM.TableLocal.Given Γ R S := by
  rw [funext he]
  exact side.given R m hn hp

theorem available (side : Side) {d s p : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (s i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    (h : Affine.Data Γ u x) (v : ∀ i, Affine.Descent.View (M i) (u i))
    (hg : ∀ i, GammaHat (d i) (M i).G) (S : ∀ i, Table.Local.Split ((M i).available (hg i)))
    (m : α → ℕ) (he : ∀ i, S i = side.split ((M i).available (hg i)) (m i)) :
    GI.Quartic.OrdinaryRAM.TableLocal.Given Γ (fun i => (M i).available (hg i)) S :=
  side.ready _ S m he (h.degree.congr fun i => (v i).size.symm)
    (Word.congr h.perms fun i => Affine.Seed.generators_eq (v i) (hg i))

end Side

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
