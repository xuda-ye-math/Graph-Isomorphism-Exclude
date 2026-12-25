module

public import Isomorphism.LogSquared.BoardRAM.Keep
public import Isomorphism.LogSquared.BoardRAM.Selection

@[expose] public section

/-! # Recover the filtered row size and the common padded width -/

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


def sample (x : Layer) (a : x.X.I) : Filter.Sample where
  X := (x.board a).Mark
  l := (x.board a).points
  nd := (x.board a).points_nodup
  all := (x.board a).covers
  test p := Keep (sys x) ⟨a,p⟩
  f p := ((x.board a).rank p).val
  inj _ _ e := (x.board a).rank.injective (Fin.ext e)

theorem original (x : Layer) (a : x.X.I) (t : Fin (sample x a).n) :
    t.val = (sample x a).f ((sample x a).l.get t) :=
  (congrArg Fin.val ((x.board a).rank.apply_symm_apply t)).symm

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem selected (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Directory.Display Γ (fun i => (sample (x i) (a i)).dir) := by
  let n := fun i => ((x i).board (a i)).points.length
  have ht := keep_at (h.liftFin n) (fun z => a z.1) (ha.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Filter.Sample.display (s := fun i => sample (x i) (a i))
    (h.ready a ha).length ht ((Num.finIndex Γ n).congr (fun z => original _ _ z.2))

theorem size (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Num Γ (fun i => count (sys (x i)) (a i)) :=
  (selected h a ha).size

theorem span : Num Γ (fun i => Boards.width (sys (x i))) := by
  let n := fun i => (x i).X.C.rows.length
  let row := fun i (a : Fin (n i)) => (x i).X.C.rows.get a
  have hs := size (h.liftFin n) (fun z => row z.1 z.2) h.data.row_index
  apply maximum h.data.rowCount (fun i j => count (sys (x i)) (row i j)) hs
  intro i b
  refine ⟨fun hb j => (fits (sys (x i)) (row i j)).trans hb,fun hb => ?_⟩
  apply Boards.width_le
  intro j
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((x i).X.C.complete j)
  exact hb k

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
