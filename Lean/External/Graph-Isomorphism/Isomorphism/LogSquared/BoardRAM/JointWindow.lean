module

public import Isomorphism.LogSquared.BoardRAM.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Recover

@[expose] public section

/-! # Merge the retained rows into a single synchronized panel -/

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

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.Quartic.Focus
open GI.RAM.First.Quartic.Inflation.Affine.Principal

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q)

abbrev panelA (hs : x.jointCommon U = true) := GeneralPair.merge ((thin x).panel (x.agrees U hs))
abbrev panelB := GeneralPair.merge (rightPanel x)

abbrev joint (hs : x.jointCommon U = true) :=
  (ShortBoards.panelA x U hs).paired (ShortBoards.panelB x)
    (ShortBoards.presentation x U x.initial) (ShortBoards.presentation x U x.X.r.second) (x.upper U x.X.r.second)

namespace Read

variable {x : α → Layer} (h : Control Γ x)
include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

theorem joint_rows :
    Column Γ (fun i => (x i).upper (U i) (x i).X.r.second)
      (fun i => (GeneralPair.window ((x i).Xtop (x i).X.r.second)
        ((x i).size * (Boards.width (sys (x i))))).rows) := by
  let S := fun i => (x i).X.r.second
  let V := fun i => (x i).upper (U i) (S i)
  have ht := h.upper U hu S h.data.coset.1
  have hw := SumRows.ones (fun i => (V i).gens) (Num.const Γ 1)
    (Atom.Probe.count (l := fun i => (V i).gens) (f := fun i => (V i).action) ht.source)
  refine ⟨ht.degree,Num.const Γ 1,ht.source,Word.congr hw ?_⟩
  intro i
  apply congrArg (Codec.permutation 1).list.put
  apply List.map_congr_left
  intro a _
  rfl

omit hu in
theorem joint_incidence :
    Word Γ (fun i => (List.ofFn fun j : Fin 1 => List.ofFn fun _ : Fin ((x i).size * (Boards.width (sys (x i)))) =>
      decide ((0 : Fin 1) = j) && true).flatten) := by
  apply GI.RAM.Quartic.Focus.square (f := fun _ j _ => decide ((0 : Fin 1) = j) && true)
    (Num.const Γ 1) (h.size.mul (span h))
  apply (Num.const _ 1).congr
  intro z
  exact (bit_true (by simp [Subsingleton.elim (0 : Fin 1) z.1.2])).symm

variable (hs : ∀ i, (x i).jointCommon (U i) = true)

theorem joint_panels (hd : Num Γ (fun i => (x i).d)) :
    Panels Γ (fun i => ShortBoards.panelA (x i) (U i) (hs i)) (fun i => ShortBoards.panelB (x i))
      (fun i => ShortBoards.presentation (x i) (U i) (x i).initial)
      (fun i => ShortBoards.presentation (x i) (U i) (x i).X.r.second)
      (fun i => (x i).upper (U i) (x i).X.r.second) := by
  let S := fun i => (x i).initial
  let T := fun i => (x i).X.r.second
  have hv := h.data.first
  have hw := h.data.coset.1
  have he := fun i => (x i).agrees (U i) (hs i)
  exact ⟨hd,panel_top h U hu S hv T he,panel_top h U hu T hw T (fun _ => rfl),
    panel_moves h U hu S hv T he,panel_moves h U hu T hw T (fun _ => rfl),
    joint_rows h U hu,joint_incidence h⟩

theorem joint (hd : Num Γ (fun i => (x i).d)) :
    PairData Γ (fun i => ShortBoards.joint (x i) (U i) (hs i)) :=
  (joint_panels h U hu hs hd).data

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
