module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionOrbit

@[expose] public section

/-! # Deduce both projective orbit readings from the displayed block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (s : ∀ b, (rowProjection (y b) (i b)).Split)
    (t : Projected Γ i s)

section
variable (z : ChiefJob) (r : Index z) (x : z.N.VectorPair)

abbrev samplePrime : Module (ZMod (correction z r x).p) (correction z r x).V :=
  inferInstanceAs (Module (ZMod z.p) (rowSpace z r))

attribute [local instance] samplePrime

theorem sampleTower : IsScalarTower (ZMod (correction z r x).p)
    (correction z r x).F (correction z r x).V :=
  inferInstanceAs (IsScalarTower (ZMod z.p) z.N.powerBase.K (rowSpace z r))

end

attribute [local instance] samplePrime sampleTower

include h t in
theorem correctionVisible (q : ∀ b, (y b).N.VectorPair)
    (hl : Word Γ (fun b => (y b).row (q b).source))
    (hr : Word Γ (fun b => (y b).row (q b).target)) :
    ∃ r, Affine.Correction.Visible Γ (fun b => correction (y b) (i b) (q b)) r := by
  refine ⟨_,Affine.Correction.directVisible (fun b => correction (y b) (i b) (q b))
    (fun b => splitTests (y b) (i b) (s b)) h.data.degree (splitChart h i s t).space
    (splitPower h i s t (fun b => (q b).source) hl) ?_⟩
  intro β Δ e k he g hg
  have inc : Inclusion Γ Δ e := ⟨k,he⟩
  have p := t.pull e inc
  have w := h.pull e inc
  let a := fun z => i (e z)
  let c := fun z => s (e z)
  let f : ∀ z, stabilizerAt (y (e z)) (a z) := fun z => (g z).val
  exact ⟨splitAction w a c p (fun z => (q (e z)).source) (hl.weaken inc) f hg,
    splitAction w a c p (fun z => (q (e z)).target) (hr.weaken inc) f hg⟩

def ReadsProjectors : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∃ s, Projected Γ (y := y) i s

theorem samplesFromBlocks (blocks : ReadsProjectors) : ReadsSamples := by
  intro α Γ y h _ i hi _ q hl hr
  obtain ⟨s,t⟩ := blocks y h i hi
  exact correctionVisible h i s t q hl hr

theorem render_projected (lines : ReadsLines) (blocks : ReadsProjectors) : Renders :=
  render_lines lines (samplesFromBlocks blocks)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
