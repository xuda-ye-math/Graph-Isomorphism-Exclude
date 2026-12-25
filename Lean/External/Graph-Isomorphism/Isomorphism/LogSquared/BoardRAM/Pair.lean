module

public import Isomorphism.LogSquared.BoardRAM.Window

@[expose] public section

/-! # Build the two shortened panels and the inverse right offset -/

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
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Focus

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (M : x.X.Lift)
    (hs : x.sameTop U M = true)

abbrev leftPanel (hs : x.sameTop U M = true) := (thin x).panel (x.agree U M hs)
abbrev rightPanel := (thin x).panel (A := Match.side x.q x.X.r.second) rfl

abbrev pair (hs : x.sameTop U M = true) :=
  (leftPanel x U M hs).paired (rightPanel x)
    (presentation x U (x.matched M)) (presentation x U x.X.r.second) (x.upper U x.X.r.second)

abbrev shift := ((symbol x) x.X.r.second.rep)⁻¹

namespace Read

variable {x : α → Layer} (h : Control Γ x)

include h

theorem shift : Scan.Table Γ (fun i => shift (x i)) :=
  (mark h (fun i => (x i).X.r.second.rep) h.data.coset.2).inv (h.size.mul (span h))

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM

variable (hs : ∀ i, (x i).sameTop (U i) (M i) = true)

theorem panels (hd : Num Γ (fun i => (x i).d)) :
    Panels Γ (fun i => leftPanel (x i) (U i) (M i) (hs i)) (fun i => rightPanel (x i))
      (fun i => ShortBoards.presentation (x i) (U i) ((x i).matched (M i)))
      (fun i => ShortBoards.presentation (x i) (U i) (x i).X.r.second)
      (fun i => (x i).upper (U i) (x i).X.r.second) := by
  let S := fun i => (x i).matched (M i)
  let T := fun i => (x i).X.r.second
  have hv := h.matched_generators M hM
  have hw := h.data.coset.1
  have he := fun i => (x i).agree (U i) (M i) (hs i)
  exact ⟨hd,panel_top h U hu S hv T he,panel_top h U hu T hw T (fun _ => rfl),
    panel_moves h U hu S hv T he,panel_moves h U hu T hw T (fun _ => rfl),
    h.upper U hu T hw,incidence h⟩

theorem pair (hd : Num Γ (fun i => (x i).d)) :
    PairData Γ (fun i => ShortBoards.pair (x i) (U i) (M i) (hs i)) :=
  (panels h U hu M hM hs hd).data

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
