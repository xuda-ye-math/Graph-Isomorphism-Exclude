module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreFixed

@[expose] public section

/-! # Convert exact rank lists to ordered archives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.ShortRead GI.RAM.First.Quartic.LabelScheme
variable {Y : α → Type} (l : ∀ i, List (Y i)) (k : ∀ i, Y i → ℕ)

theorem marksVisible (w : Word Γ (fun i => Codec.nat.list.put ((l i).map (k i)))) :
    Archive.Visible Γ (fun i y => ones (k i y)) l := by
  let m := fun i => (l i).length
  have hn : Num Γ m :=
    w.headField.congr fun i => (field_zero _ _).trans (List.length_map _)
  let s := fun i => (l i).map (k i)
  let j : ∀ z : Σ i, Fin (m i), Fin (s z.1).length :=
    fun z => ⟨z.2.val,by unfold s; rw [List.length_map]; exact z.2.isLt⟩
  apply Archive.visible hn
  apply (Restrict.get_num (xs := fun z : Σ i, Fin (m i) => s z.1)
    (w.liftFin m) (i := j) (Num.finIndex Γ m)).congr
  intro z
  simp only [s,j,List.get_eq_getElem,List.getElem_map]

theorem alphabetVisible (n : Num Γ (fun i => (l i).length))
    (ok : ∀ i j, k i ((l i).get j) = j.val) :
    Archive.Visible Γ (fun i y => ones (k i y)) l := by
  apply Archive.visible n
  exact Num.congr (Num.finIndex Γ _) fun z => (ok z.1 z.2).symm

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
