module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Direct

@[expose] public section

/-! # Read off the small-width branch and base point of every installed site -/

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

variable {G : Type} [Group G] {d s n m B E W : ℕ}
    (R : Numbered d s G) (ρ : RightAction G (Fin n))

structure Standard (N : Star.Node ρ.toPerm.range) (u : Star.Site ρ B E W) : Prop where
  zero : u.point.val = 0
  single : n = 1 → u.part.group = ⊤
  active : 1 < n → u.part = N
  size : n ≤ E
  direct : ∀ (b : n ≤ B) (e : n ≤ E), u.refinement =
    Star.direct (Star.partList R ρ u.part) (Star.onRows ρ u.part) u.point b e

variable {k w : ℕ} {τ : RightAction G (Fin k)} (F : Star.Flags.Parts τ)

theorem installed (main : GI.CFSG) (hs : F.Genuine ρ)
    (hb : 1 ≤ B) (he : n ≤ E) (hw : CFSG.Scale.outerPower+1 ≤ w)
    (trees : F.LargeTrees ρ B E) (j : ℕ) (hj : j < k) (a : (F.tags ρ j).Index) :
    Standard (Scope.stabilizer R (F.tags ρ j).tableAction a).base (F.localAction ρ a)
      (F.designated ρ a) (F.install ρ R main hs hb he hw trees j hj a) := by
  have limit := (F.width_le ρ a).trans he
  unfold Star.Flags.Parts.install
  split
  · rename_i one
    exact ⟨rfl,fun _ => rfl,fun h => (h.ne one.symm).elim,limit,fun _ _ => rfl⟩
  rename_i many
  refine ⟨rfl,fun h => (many h).elim,fun _ => rfl,limit,?_⟩
  intro b _
  dsimp only
  rw [dite_eq_left b]

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
