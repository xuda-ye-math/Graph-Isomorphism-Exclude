module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairCover
public import Isomorphism.LogSquared.CoordinateRAM.PlainRows

@[expose] public section

/-! # Recover pairings from the first accepted uncompressed trial -/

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


variable [∀ i, Nontrivial (M i).V]

def selectedPair {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} (C : M.Chief) [Nontrivial M.V] (j : C.activeSlots) :
    ℕ → ℕ → Prop :=
  match outcome C j with
  | none => fun _ _ => False
  | some y => MatchPlay.trialPair y.1 y.2

include h ha hp main plain in
theorem readOutcomePair {b v : α → ℕ} (hb : Num Γ b) (hv : Num Γ v) :
    Num Γ (fun i => bit (selectedPair (C i) (a i) (b i) (v i))) := by
  obtain ⟨k,f,inj,w⟩ := plainRows h a ha main hp plain
  apply Num.congr (MatchPlay.pairOfScan w hb hv)
  intro i
  let d := plainDeck a k f inj i
  change bit (MatchPlay.scanPair d _ _) = _
  unfold selectedPair
  cases ho : outcome (C i) (a i) <;> unfold MatchPlay.scanPair
  · change Models.scan d.rows = none at ho
    rw [ho]
  · rename_i y
    change Models.scan d.rows = some y at ho
    rw [ho]
    rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
