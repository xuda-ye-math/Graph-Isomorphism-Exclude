module

public import Isomorphism.LogSquared.BoardRAM.Sample

@[expose] public section

/-! # Transport the retained marks through their original row positions -/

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

theorem row_letter (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
    (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i)))
    (k : ∀ i, Fin (count (sys (x i)) (a i))) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (index (sys (x i)) ((x i).perm (g i) (a i))
      (carry (sys (x i)) (g i) (a i) _ rfl ((index (sys (x i)) (a i)).symm (k i)))).val) := by
  let p := fun i => (index (sys (x i)) (a i)).symm (k i)
  let b := fun i => (x i).perm (g i) (a i)
  let q := fun i => carry (sys (x i)) (g i) (a i) (b i) rfl (p i)
  have orig := ((selected h a ha).unpack k hk).1
  have ht := (pass h g hg a ha).shift (fun i => ((x i).board (a i)).rank (p i).val) orig
  have dst : Num Γ (fun i => (((x i).board (b i)).rank (q i).val).val) := by
    apply ht.congr
    intro i
    erw [Equiv.symm_apply_apply]
    rfl
  exact (selected h b (target h g hg a ha)).number q dst dst

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
