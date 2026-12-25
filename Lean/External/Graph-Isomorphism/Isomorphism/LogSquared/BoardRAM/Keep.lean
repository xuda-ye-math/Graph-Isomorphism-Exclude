module

public import Isomorphism.LogSquared.BoardRAM.Coordinates

@[expose] public section

/-! # Retain the full natural alphabet or the prescribed regular marker orbit -/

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
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem keep (p : ∀ i, Points (x i))
    (hp : Num Γ (fun i => (pointNumber (sys (x i)) (p i)).val)) :
    Num Γ (fun i => bit (Keep (sys (x i)) (p i))) := by
  let a := fun i => anchor (sys (x i)) (place (p i))
  have ha := base h (fun i => place (p i)) (parent h p hp)
  let short := fun i => GI.Height.letters (Boards.Atom (a i)) < 9
  unfold Formula.Num
  apply cases_word (P := short) (regular h.mask a (display h a ha))
  · let f := @Subtype.val α short
    let w := h.reindex f
    have hz := marker w (fun i => a (f i)) (ha.reindex f) (fun i => i.property)
    have he := together w (fun i => seed (a (f i)) i.property) (fun i => p (f i))
      hz (hp.reindex f)
    refine (he.congr ?_).ones
    intro i
    exact congrArg bit (propext ⟨fun r _ => r,fun r => r i.property⟩)
  · refine ((Num.const _ 1).congr ?_).ones
    intro i
    exact (bit_true (fun hs => (i.property hs).elim)).symm

theorem keep_at (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i)))
    (k : ∀ i, Fin (((x i).board (a i)).points.length)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (Keep (sys (x i)) ⟨a i,((x i).board (a i)).rank.symm (k i)⟩)) := by
  apply keep h
  apply (point_table h).number (fun i => ⟨a i,((x i).board (a i)).rank.symm (k i)⟩) ha
  exact hk.congr (fun i => (congrArg Fin.val
    (((x i).board (a i)).rank.apply_symm_apply (k i))).symm)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
