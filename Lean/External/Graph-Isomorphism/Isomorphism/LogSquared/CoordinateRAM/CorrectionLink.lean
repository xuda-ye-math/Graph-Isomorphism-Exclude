module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionReply

@[expose] public section

/-! # Apply the solvable scalar routine after each projective comparison -/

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


open Affine.Correction

def lineBits (y : ChiefJob) (i : Index y) (q : y.N.VectorPair) :=
  let z := correction y i q
  Solvable.reply z.act z.reply

def ReadsLines : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, (y b).N.VectorPair,
      Word Γ (fun b => (y b).row (q b).source) →
      Word Γ (fun b => (y b).row (q b).target) →
      Word Γ (fun b => lineBits (y b) (i b) (q b))

def ReadsSamples : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, (y b).N.VectorPair,
      Word Γ (fun b => (y b).row (q b).source) →
      Word Γ (fun b => (y b).row (q b).target) →
      ∃ r : ∀ b, (correction (y b) (i b) (q b)).Reading,
        Affine.Correction.Visible Γ (fun b => correction (y b) (i b) (q b)) r

theorem correctedBranch (lines : ReadsLines) (samples : ReadsSamples) : ReadsBranch := by
  intro α Γ y h l i hi u q hl hr
  obtain ⟨r,s⟩ := samples y h l i hi u q hl hr
  have w := lines y h l i hi u q hl hr
  exact (s.restore w).congr fun b => correction_eq (y b) (i b) (q b)

theorem render_lines (lines : ReadsLines) (samples : ReadsSamples) : Renders :=
  render_branch (correctedBranch lines samples)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
