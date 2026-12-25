module

public import Isomorphism.LogSquared.CoordinateRAM.PointCellBlock

@[expose] public section

/-! # Separate singleton letter rows from stationary block products -/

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
variable {m : α → ℕ} (u : ∀ i, (b i).z.N.G →* Perm (m i))
    (hm : Num Γ m)

variable (s : Selected Γ b)
    (nav : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Navigates Δ (fun i => b (e i)) (fun i => u (e i)))
    (fixed : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Stationary Δ (fun i => b (e i)) (fun i => u (e i)))
include hm s nav fixed

theorem cellTest (g : ∀ i, (b i).z.R.here (b i).z.c (b i).z.main (b i).z.O)
    (hg : Scan.Table Γ (fun i => u i (g i).val.val))
    (c d : ∀ i, (b i).board.Cell)
    (hc : PointBoard.Located Γ (fun i => (b i).board) c)
    (hd : PointBoard.Located Γ (fun i => (b i).board) d)
    (P : α → Prop) (rulesAt : ∀ i, (b i).rules (g i) (c i) (d i) (P i)) :
    Num Γ (fun i => bit (P i)) := by
  let L := fun i => (b i).z.tag ((b i).position (c i).1) = 0
  apply cases_word (P := L) (bit_isZero (s.read (fun i => (c i).1) hc.site).tag)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let q := fun i : Subtype L => _root_.Classical.choice
      ((b (e i)).facts (g (e i)) (c (e i)) (d (e i)) (P (e i)) (rulesAt (e i)) i.property)
    have hw : Scan.Table (Γ.reindex e) (fun i => u (e i) (g (e i)).val.val) := Word.weaken hg inc
    change Num (Γ.reindex e) (fun i => bit (P (e i)))
    with_reducible_and_instances
      exact fromBlock (b := fun i => b (e i)) (fun i => u (e i)) (hm.weaken inc)
        (s.pull inc) (nav inc) (fixed inc) (fun i => g (e i)) hw
        (fun i => c (e i)) (fun i => d (e i)) (hc.pull inc) (hd.pull inc)
        (fun i => P (e i)) q
  · apply Num.congr (Num.const _ 1)
    exact fun i => (bit_true ((rulesAt i.val).1 i.property)).symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
