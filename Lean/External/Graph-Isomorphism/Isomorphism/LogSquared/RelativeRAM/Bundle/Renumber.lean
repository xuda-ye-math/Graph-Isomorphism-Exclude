module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Survive

@[expose] public section

/-! # Finding a surviving name by its position in the original family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
variable {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)}
    (h : RelativeFactorPlay.Data Γ p y)
include h

theorem restore_index (a : ∀ i, Family.index (p i) (y i))
    (w : Num Γ (fun i => (Family.old (p i) (y i) (a i)).val)) :
    Num Γ (fun i => (a i).val) := by
  let n := fun i => (Family.live (p i) (y i)).length
  have s := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have t := First.Direct.Mask.equal (Γ := Γ.bindFin n)
    (x := fun i => Family.old (p i.1) (y i.1) (a i.1))
    (y := fun i => Family.old (p i.1) (y i.1) i.2)
    (w.liftFin n) (former s Sigma.snd (Num.finIndex Γ n))
  apply firstFin (survivors h).count (p := fun i j =>
    Family.old (p i) (y i) (a i) = Family.old (p i) (y i) j) t a (fun _ => rfl)
  intro i j hj e
  exact hj.ne (congrArg Fin.val (Factors.injective _ _ e.symm))

theorem locate (a : ∀ i, (Work.seed (p i) (y i)).Index) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, (Work.part (p i) (y i)).acting)
    (hg : Scan.Table Γ (fun i => (Work.localScope (p i) (y i)).base.action (g i))) :
    Num Γ (fun i => ((Factors.slots (Work.seed (p i) (y i))).act (a i) (g i)).val) := by
  let z := fun i => Work.seed (p i) (y i)
  apply First.Affine.Chart.Orbit.sectionIndex (fun i => Work.part (p i) (y i)) z
    h.size h.seeded.marker h.seeded.root h.seeded.reps
    (fun i => (z i).pos (a i) * (g i).val) _ _ (fun _ => Factors.locate_spec _ _)
  apply Word.congr ((position h a ha).mul hg h.size)
  intro i
  exact congrArg (Codec.permutation (p i).x.s).put
    (map_mul (p i).x.D.base.action ((z i).pos (a i)) (g i).val).symm

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
