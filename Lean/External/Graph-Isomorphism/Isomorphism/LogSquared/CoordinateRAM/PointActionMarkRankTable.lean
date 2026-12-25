module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkRank

@[expose] public section

/-! # Compute the large-slot permutation from numerical forward ranks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape
namespace Branch
open PointBoard

theorem fromRanks {b : α → Branch} (h : Positions Γ (fun i => (b i).z))
    (g : ∀ i, (b i).Actor)
    (forward : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (b (e i)).z.Row, Num Δ (fun i => ((b (e i)).board.numberAt (s i)).val) →
      Num Δ (fun i => ((b (e i)).board.numberAt ((g (e i)).val.outer (s i))).val))
    (j : ∀ i, (b i).z.R.Big)
    (hj : Spectral.At Γ (fun i => (b i).z.slots) (fun i => (j i).val))
    (hn : Num Γ (fun i => (b i).z.width (j i))) :
    Scan.Table Γ (k := fun i => (b i).z.width (j i))
      (fun i => (b i).restored (g i) (j i)) := by
  refine projectTable (b := b) h g ?_ j hj hn
  intro β Δ e inc s hs
  have w := (indexedRank (Γ := Δ) (a := fun i => (b (e i)).board) s).mp hs
  exact (indexedRank (Γ := Δ) (a := fun i => (b (e i)).board)
    (fun i => (g (e i)).val.outer (s i))).mpr (forward inc s w)

end Branch

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
