module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartScan

@[expose] public section

/-! # The four numerical ranks in an uncompressed recognition outcome -/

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

def selectedActions {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} (C : M.Chief) [Nontrivial M.V] (j : C.activeSlots) :
    ModelPlay.Operations :=
  match outcome C j with
  | none => fun _ _ _ _ _ => False
  | some y => MatchPlay.trialOps y.1 y.2

include h ha hp main plain in
theorem readOutcomeActions {b v x y : α → ℕ} (hb : Num Γ b) (hv : Num Γ v)
    (hx : Num Γ x) (hy : Num Γ y) (t : ModelPlay.Question) :
    Num Γ (fun i => bit (selectedActions (C i) (a i) (b i) (v i) (x i) (y i) t)) := by
  obtain ⟨k,f,inj,w⟩ := plainRows h a ha main hp plain
  apply Num.congr (MatchPlay.opsOfScan w hb hv hx hy t)
  intro i
  let d := plainDeck a k f inj i
  change bit (MatchPlay.scanOps d _ _ _ _ _) = _
  unfold selectedActions
  cases ho : outcome (C i) (a i) <;> unfold MatchPlay.scanOps
  · change Models.scan d.rows = none at ho
    rw [ho]
  · rename_i y
    change Models.scan d.rows = some y at ho
    rw [ho]
    rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
