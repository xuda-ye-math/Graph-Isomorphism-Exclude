module

public import Isomorphism.LogSquared.CoordinateRAM.PointCellTest

@[expose] public section

/-! # Reduce every product at matching cells to one stationary query -/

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

theorem allCells
    (hs : ∀ j : ∀ i, Fin (b i).board.s.length, Num Γ (fun i => (j i).val) →
      Scan.Table Γ (fun i => u i ((b i).source (j i)))) :
    JobTape.Products Γ (fun i => (b i).board) := by
  intro g hg c d hc hd follow
  with_reducible_and_instances
    have top := originalElement (b := b) u hm hs g hg
    refine top.elim fun t ht => ?_
    let P := fun i => (b i).board.multiplies (g i) (c i) (d i)
    refine cellTest u hm s nav fixed t ht.1 c d hc hd P ?_
    intro i
    have e := follow i
    dsimp only [P] at e ⊢
    rw [ht.2 i] at e ⊢
    exact (b i).transfer (t i) (c i) (d i) e

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
