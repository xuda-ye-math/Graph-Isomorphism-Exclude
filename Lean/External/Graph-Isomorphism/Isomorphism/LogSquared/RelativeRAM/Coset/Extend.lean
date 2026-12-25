module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Schedule

@[expose] public section

/-! # Generate one step and suppress a repeated quotient exactly as the chain does -/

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

variable {T : Type} [Group T] {B : ℕ} {S U : Star.Node T}

abbrev tape {H : Type} [Group H] (D : Star.Listing T) (f : H →* T)
    (C : Star.Chain B S) := (links C).flatMap (frame D f)

theorem transport {H : Type} [Group H] (D : Star.Listing T) (f : H →* T)
    (e : U = S) (C : Star.Chain B U) :
    tape D f (e ▸ C : Star.Chain B S) = tape D f C := by
  subst S
  rfl

theorem extension {H : Type} [Group H] (D : Star.Listing T) (f : H →* T)
    (le : S.group ≤ U.group) (hw : S.group.relIndex U.group ≤ B)
    (C : Star.Chain B U) :
    tape D f (Star.extend D le hw C) =
      if (S.points D).length = (U.points D).length then tape D f C
      else Driver.frame (legend (S.above D U f le)) ++ tape D f C := by
  unfold Star.extend
  split
  · exact transport D f _ C
  rfl

theorem extend_word {d : α → Domain} {H : α → Type} [∀ i, Group (H i)]
    (h : Readable Γ d) (U : ∀ i, Star.Node (d i).G)
    (f : ∀ i, H i →* (d i).G) (le : ∀ i, (d i).S.group ≤ (U i).group)
    (r : Readable Γ (fun i => (d i).upper (U i)))
    {b : α → ℕ} (hw : ∀ i, (d i).S.group.relIndex (U i).group ≤ b i)
    (C : ∀ i, Star.Chain (b i) (U i))
    (w : Word Γ (fun i => tape (d i).D (f i) (C i))) :
    Word Γ (fun i => tape (d i).D (f i) (Star.extend (d i).D (le i) (hw i) (C i))) := by
  apply (Word.iteEq h.count r.count w ((Fields.frame_word (above h U f le r)).append w)).congr
  intro i
  exact (extension (d i).D (f i) (le i) (hw i) (C i)).symm

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
