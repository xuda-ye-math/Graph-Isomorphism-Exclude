module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreGrid

@[expose] public section

/-! # Reduce the generator list to visible bounded masks and frame indices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Positions.Mixed (limit level)
variable (d : Lengths Γ x)

def CutReads (Γ : Formula.Context α) (r : α → ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ t : ∀ i, Finset (x (e i)).LightSite,
      (∀ i, (t i).card ≤ limit (r (e i)) (level (x (e i)).u)) →
      LightMask Δ (fun i => x (e i)) t →
    ∀ j : ∀ i, Fin (frames (x (e i)) (z (e i)) (r (e i))).length,
      Num Δ (fun i => (j i).val) →
      PermList Δ (fun i => (filtered (x (e i)) (z (e i))
        (t i,(frames (x (e i)) (z (e i)) (r (e i))).get (j i))).map (perm z (e i)))

abbrev encoded (i : α) (q : Input (x i) (z i)) :=
  (Codec.permutation (x i).points.length).list.put ((filtered (x i) (z i) q).map (perm z i))

theorem kernel_from_cuts (a : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (p : Num Γ (fun i => limit (r i) (level (x i).u)))
    (n : Num Γ (fun i => (frames (x i) (z i) (r i)).length))
    (one : CutReads z Γ r) :
    PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i)) := by
  have rows : Archive.Visible Γ (encoded z) (fun i => menu (x i) (z i) (r i)) := by
    refine grid (fun i => masks (x i) (r i)) (fun i => frames (x i) (z i) (r i))
      (encoded z) (fun i => (x i).lightDeck.code) (masks_visible a B p) n ?_
    intro β Δ e inc t ht read j hj
    exact one e inc t (fun i => (candidates_iff _ _ (x (e i)).lightPlaces.full _).mp (ht i))
      read j hj
  refine kernel z a.toLengths rows.count ?_
  intro β Δ e inc j hj
  obtain ⟨m,he⟩ := inc
  exact (rows.pull e m he).get j hj

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
