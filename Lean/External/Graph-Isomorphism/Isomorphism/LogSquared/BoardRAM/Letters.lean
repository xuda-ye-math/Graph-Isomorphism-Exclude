module

public import Isomorphism.LogSquared.BoardRAM.Padded
public import GIReduce.Bound.LogSquared.Boards.Motion

@[expose] public section

/-! # Flat numbering of the shortened matching action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.Abelian.Preliminary
open GI.LogSquared.Boards
open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables GI.Tables.Fixed GI.LogSquared.Feedback
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.Quartic.Aligned.Common

open GI.Abelian.Heavy.Compute.Central

variable (x : Layer)

abbrev thin := Boards.motion x.valid x.accepted x.common x.X.B x.gen x.num x.onto
abbrev symbol := (thin x).marks.comp x.q
abbrev owner (k : Fin (x.size * Boards.width (sys x))) := x.num.symm k.divNat

theorem owner_code (k : Fin (x.size * Boards.width (sys x))) :
    x.X.code (owner x k) = k.val / Boards.width (sys x) + 1 := by
  rw [x.code,owner,x.num.apply_symm_apply]
  rfl

theorem mark_value (g : x.X.H) (k : Fin (x.size * Boards.width (sys x))) :
    (symbol x g k).val =
      (Boards.stretch (sys x) g (owner x k) _ rfl k.modNat).val +
        Boards.width (sys x) * (x.rowMap g k.divNat).val := by
  have he : Wreath.blockLetters x.num (Boards.width (sys x)) (owner x k,k.modNat) = k := by
    change finProdFinEquiv (x.num (x.num.symm k.divNat),k.modNat) = _
    rw [x.num.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply k
  have hm := Boards.letters_apply x.valid x.accepted x.common x.X.B x.gen x.num g
    (owner x k) k.modNat
  erw [he] at hm
  have hr := x.row_apply g (owner x k)
  rw [owner,x.num.apply_symm_apply] at hr
  change (Boards.shortLetters x.valid x.accepted x.common x.X.B x.gen x.num (x.q g) k).val = _
  rw [hm,hr]
  rfl

end GI.LogSquared.Wide.Wire.ShortBoards
end
