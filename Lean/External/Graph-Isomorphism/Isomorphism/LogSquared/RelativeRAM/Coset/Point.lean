module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Extend

@[expose] public section

/-! # The direct refinement only tests whether a generator fixes the chosen point -/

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

abbrev fixes (t : Tag) := Star.fixed (Star.onRows t.child.action t.S.part) [t.S.point]
abbrev full (t : Tag) := Star.fixed (Star.onRows t.child.action t.S.part) []

variable {t : α → Tag}

theorem top (s : Screen Γ t) : Readable Γ (fun i => inner (t i) (full (t i))) := by
  refine ⟨s.size,s.sublist,?_⟩
  intro β Δ e _ g _
  apply (Num.const Δ 1).congr
  exact fun _ => (bit_true (Subgroup.mem_top _)).symm

theorem holds (t : Tag) (g : t.part) : g ∈ (fixes t).group ↔
    ((embed t g)⁻¹ t.S.point) = t.S.point := by
  rw [fixes,Star.fixed_iff,List.forall_mem_singleton]
  rfl

theorem fixed (s : Screen Γ t) (pt : Num Γ (fun i => (t i).S.point.val)) :
    Readable Γ (fun i => inner (t i) (fixes (t i))) := by
  refine ⟨s.size,s.sublist,?_⟩
  intro β Δ e inc g hg
  have size := s.size.weaken inc
  have a := pt.weaken inc
  have img := (hg.inv size).apply (j := fun i => (t (e i)).S.point) a
  apply (First.Direct.Mask.equal (x := fun i => (embed (t (e i)) (g i))⁻¹ (t (e i)).S.point)
    (y := fun i => (t (e i)).S.point) img a).congr
  exact fun i => congrArg bit (propext (holds _ (g i)).symm)

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
