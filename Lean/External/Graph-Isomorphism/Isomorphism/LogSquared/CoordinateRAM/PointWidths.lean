module

public import Isomorphism.LogSquared.CoordinateRAM.PointAccess

@[expose] public section

/-! # Reduce span lookup to block positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.RAM.Quartic

abbrev Block (v : Branch) := v.z.R.Blocks v.z.c v.z.main v.z.O
abbrev origin (v : Branch) := v.z.R.underlying v.z.c v.z.main v.z.O
abbrev width (v : Branch) (x : v.Block) := v.sizeAt (.inl x)

theorem block_of_zero (v : Branch) (r : v.z.Row) (h : v.z.tag r = 0) :
    ∃ x : v.Block, v.z.origin r = v.origin x ∧ v.sizeAt r = v.width x := by
  cases r with
  | inl x => exact ⟨x,rfl,rfl⟩
  | inr x => exact absurd h (Nat.succ_ne_zero _)

theorem size_of_letter (v : Branch) (r : v.z.Row) (h : v.z.tag r ≠ 0) :
    v.sizeAt r = 1 := by
  cases r with
  | inl x => exact (h rfl).elim
  | inr x => rfl

def WidthAt (Γ : Formula.Context α) (b : α → Branch) :=
  ∀ x : ∀ i, (b i).Block,
    Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).origin (x i)) →
    Num Γ (fun i => (b i).width (x i))

def Widths (Γ : Formula.Context α) (b : α → Branch) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    WidthAt Δ (fun i => b (e i))

theorem fieldSizes (h : Widths Γ b) (r : ∀ i, (b i).z.Row)
    (hr : Site Γ (fun i => (b i).z) r) : Num Γ (fun i => (b i).sizeAt (r i)) := by
  let P := fun i => (b i).z.tag (r i) = 0
  apply cases_word (P := P) (bit_isZero hr.tag)
  · let f := @Subtype.val α P
    choose x eq sz using fun i : Subtype P => (b (f i)).block_of_zero (r (f i)) i.property
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    obtain ⟨j,hj,hv⟩ := hr.slot.weaken inc
    apply Word.congr (h inc x ⟨j,hj,fun i => (hv i).trans (eq i)⟩)
    intro i
    dsimp only [f] at *
    rw [sz i]
  · apply Word.congr (Num.const _ 1)
    intro i
    dsimp only
    rw [(b i.val).size_of_letter (r i.val) i.property]

theorem fromWidths (h : Selected Γ b) (w : Widths Γ b) :
    PointBoard.Lengths Γ (fun i => (b i).board) := by
  apply h.lengths
  intro β Δ e inc r hr
  have t : Widths Δ (fun i => b (e i)) := by
    intro γ Θ f j
    exact w (Δ := Θ) (e := fun i => e (f i))
      ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  exact fieldSizes t r hr

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
