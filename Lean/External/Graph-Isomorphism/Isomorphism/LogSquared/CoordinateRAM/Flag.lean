module

public import Isomorphism.LogSquared.CoordinateRAM.PlainRows
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIReduce.LogSquared.Coordinates.NativeCriterion

@[expose] public section

/-! # Read the extra-line flag from the actual ordered scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))

open GI.RAM.First.Quartic.LabelScheme
open MatchPlay

private theorem readPrime {n : ℕ} (z : Answer n) :
    Formula.field ((resultCode (some z)).drop 1) 1 = z.1.val.p := by
  simp only [resultCode,answerCode,ModelPlay.code,List.drop_succ_cons,List.drop_zero,
    List.append_assoc,field_succ,field_zero]

include h ha hp main plain in
theorem extraFlag : Num Γ (fun i => bit (refineSlot (C i) (a i) = true)) := by
  have w := encodedOutcome h a ha main hp plain
  have m := (w.drop (Num.const Γ 1)).field (Num.const Γ 1)
  have hit := bit_not (bit_isZero w.length)
  have different := bit_not (bit_eq_num m h.data.prime)
  apply (bit_and hit different).congr
  intro i
  apply congrArg bit
  apply propext
  rw [refineSlot,ite_eq_right (plain i)]
  cases outcome (C i) (a i) with
  | none => simp [resultCode]
  | some z =>
    rw [readPrime]
    simp [resultCode,ne_eq]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
