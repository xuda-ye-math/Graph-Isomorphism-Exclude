module

public import Isomorphism.LogSquared.CoordinateRAM.ColumnGrid

@[expose] public section

/-! # Write each elementary column in the ambient special linear coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}

theorem linePull (w : Line Γ B t v) {β : Type} {Δ : Context β} {e : β → α}
    (u : Inclusion Γ Δ e) :
    Line Δ (fun z => B (e z)) (fun z => t (e z)) (fun z => v (e z)) :=
  Word.weaken (w := fun i => packRow (B i).pack (v i)) w u

theorem spacePull (s : Space Γ B m) {β : Type} {Δ : Context β} {e : β → α}
    (u : Inclusion Γ Δ e) :
    Space Δ (fun z => B (e z)) (fun z => m (e z)) :=
  ⟨s.field.weaken u,s.dim.weaken u,s.count.weaken u⟩

theorem translationGrid (s : Space Γ B m) (w : Line Γ B t v) (ht : Num Γ t)
    (hj : Num Γ j) (g : ∀ i, SL(m i,(B i).K))
    (h : ∀ i, Column Fin.val (v i) (j i) (g i)) :
    Grid Γ B m (fun i => (g i).val) := by
  let k := fun z : Σ i, Fin (m i) => m z.1
  apply grid s.dim
  apply line (s.dim.liftFin m)
  have a := matrixEntry ((s.field.lift m).lift k) ((w.lift m).lift k)
    ((ht.liftFin m).liftFin k) ((hj.liftFin m).liftFin k)
    ((Num.finIndex Γ m).liftFin k) (Num.finIndex _ k)
  exact a.congr fun z => (h z.1.1 z.1.2 z.2).symm

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
