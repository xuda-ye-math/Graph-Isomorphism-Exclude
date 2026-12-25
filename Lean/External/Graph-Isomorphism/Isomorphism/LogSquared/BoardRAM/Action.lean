module

public import Isomorphism.LogSquared.BoardRAM.Letters

@[expose] public section

/-! # Read permutations on the shortened matching alphabet -/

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

theorem mark_value (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
    (k : ∀ i, Fin ((x i).size * Boards.width (sys (x i)))) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (symbol (x i) (g i) (k i)).val) := by
  let a := fun i => owner (x i) (k i)
  have hw := span h
  have ht := h.row g hg
  have hd := Atom.Prime.divide hk hw
  have hr : Num Γ (fun i => (k i).modNat.val) :=
    (hk.sub (hw.mul hd)).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)
  have ha := (hd.add (Num.const Γ 1)).congr (fun i => (owner_code (x i) (k i)).symm)
  have hy := ht.apply (j := fun i => (k i).divNat) hd
  have hz := pad h g hg a ha (fun i => (k i).modNat) hr
  exact (hz.add (hw.mul hy)).congr (fun i => (ShortBoards.mark_value (x i) (g i) (k i)).symm)

theorem mark (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i))) :
    Scan.Table Γ (fun i => symbol (x i) (g i)) := by
  let n := fun i => (x i).size * Boards.width (sys (x i))
  exact Scan.table (h.size.mul (span h)) (mark_value (h.liftFin n) (fun z => g z.1)
    (hg.liftFin n) Sigma.snd (Num.finIndex Γ n))

theorem marks (l : ∀ i, List (x i).X.H)
    (hl : PermList Γ (fun i => (l i).map (x i).X.cover)) :
    PermList Γ (fun i => (l i).map (symbol (x i))) := by
  let n := fun i => (l i).length
  apply Atom.Probe.mapTables (l := l) (fun i => symbol (x i))
    (Atom.Probe.count (l := l) (f := fun i => (x i).X.cover) hl)
  exact mark (h.liftFin n) (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => (x i).X.cover) hl h.data.degree)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
