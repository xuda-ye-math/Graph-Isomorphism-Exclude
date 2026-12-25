module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightCells

@[expose] public section

/-! # Compile chart relaxation on the actual subset table and only the short cells -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.LogSquared.Positions.Mixed (limit level)
attribute [local instance] pointType ambientEq
variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    (h : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (hs : PermList Γ (fun i => ((x i).initialList (L i).slots).map (x i).stabilizerAction))

abbrev onNames (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (c : a.upper → a.Batches r) :=
  a.relaxed l c (namesIntersection a.D l a.s)

include h B hs in
theorem Names.relax (p : Num Γ (fun i => limit (r i) (level (x i).u)))
    (c : ∀ i, (x i).upper → (x i).Batches (r i))
    (t : ∀ i, (x i).upper)
    (read : CellReader Γ x r (fun i => c i (t i))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      ((x i).onNames (L i) (c i) (t i))) := by
  have panel := h.panel B L hs
  have start := paddedCells L (fun i => c i (t i)) p panel (@read)
  exact panel.evaluate start

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
