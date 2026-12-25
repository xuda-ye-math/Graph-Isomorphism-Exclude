module

public import Isomorphism.LogSquared.RelativeRAM.Power.Climb

@[expose] public section

/-! # Representing a stabilizer over the original root with just one sifting pass -/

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
variable (x : Fiber) {m : ℕ} (σ : RightAction x.H (Fin m)) (a : Fin m)
    (hi : x.denote.ker ≤ σ.stabilizer a)

/-- The root order of the denominator generators survives compression
and restriction to every stabilizer encountered by the program. -/
theorem relations_image :
    x.relations.map x.D.base.action = compressGenerators (x.T.relations.map x.R.action) := by
  unfold Fiber.relations VisibleTable.relations
  rw [Fibers.compress_map]
  apply congrArg
  rw [List.map_map]
  apply List.map_congr_left
  intro g hg
  have hk : g ∈ x.μ.ker := by
    rw [← x.T.invisible]
    exact Subgroup.subset_closure hg
  obtain ⟨y,rfl⟩ := x.hi hk
  dsimp only [Function.comp_apply]
  rw [x.D.inverse]
  rfl

def nested (hi : x.denote.ker ≤ σ.stabilizer a) : Fiber where
  toAtlas := x.toAtlas
  H := σ.stabilizer a
  D :=
    let D := Scope.stabilizer x.D.base σ a
    { x.D.comp D with gens := D.gens, generated := D.generated }
  hi := by
    intro g hg
    obtain ⟨y,rfl⟩ := x.hi hg
    exact ⟨⟨y,hi (show y ∈ x.denote.ker from hg)⟩,rfl⟩

abbrev port := x.h.port.pull x.D.embed

theorem inherited :
    (nested x σ a hi).relations = Service.liftList (σ.stabilizer a) x.relations
      (x.rel_exact.le.trans hi) := by
  apply List.map_injective_iff.mpr (nested x σ a hi).D.base.injective
  rw [relations_image]
  change _ = (Service.liftList (σ.stabilizer a) x.relations _).map
    (⇑x.D.base.action ∘ (σ.stabilizer a).subtype)
  rw [← List.map_map,Service.liftList_map,relations_image]
  rfl

theorem switch {A : Type} (b : ∀ l : List x.H, listGroup l = x.denote.ker → A)
    {l r : List x.H} (hl : listGroup l = x.denote.ker) (hr : listGroup r = x.denote.ker)
    (e : l = r) : b l hl = b r hr := by
  subst r
  rfl

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
