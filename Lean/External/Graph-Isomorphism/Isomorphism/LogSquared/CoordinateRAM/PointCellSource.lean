module

public import Isomorphism.LogSquared.CoordinateRAM.PointCellLink

@[expose] public section

/-! # Realize both identity and generator queries by elements of the cut group -/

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

theorem atOne (v : Branch) : v.intoBoard 1 = 1 := by
  with_reducible_and_instances exact map_one v.actual

include hm in
theorem originalElement
    (hs : ∀ j : ∀ i, Fin (b i).board.s.length, Num Γ (fun i => (j i).val) →
      Scan.Table Γ (fun i => u i ((b i).source (j i))))
    (g : ∀ i, (b i).board.A.ambient) (hg : PointBoard.Indexed Γ (fun i => (b i).board) g) :
    ∃ t : ∀ i, (b i).z.R.here (b i).z.c (b i).z.main (b i).z.O,
      Scan.Table Γ (fun i => u i (t i).val.val) ∧
      ∀ i, g i = (b i).intoBoard (t i) := by
  cases hg with
  | unit =>
    refine ⟨fun _ => 1,?_,fun i => (atOne (b i)).symm⟩
    apply Word.congr (Scan.Table.identity hm)
    intro i
    exact congrArg (Codec.permutation _).put (map_one (u i)).symm
  | generator j hj =>
    exact ⟨fun i => (b i).generator (j i),hs j hj,fun i => (b i).listed (j i)⟩

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
