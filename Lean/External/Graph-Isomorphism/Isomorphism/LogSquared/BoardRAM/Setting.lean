module

public import Isomorphism.LogSquared.BoardRAM.Action
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Setting
public import GIReduce.Bound.LogSquared.Selected.First

@[expose] public section

/-! # The canonical selected rows in the charged layer -/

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
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]


def current (x : Setting) (hs : x.C.selected = true) : Layer := by
  let hc := x.cut.toValid
  let δ := (hc.selected_iff.mp hs).choose
  let E := hc.selectedRows
  letI : ∀ i, (E i).Characteristic := hc.selectedRows_characteristic hs x.uniform
  have ha : ∀ i, GI.Abelian.Heavy.Accept (E i) :=
    hc.selectedRows_accepted hs x.uniform
  have norm : ∀ i, (E i).Normal := fun _ => inferInstance
  let rows : Match.Common x.π x.e (x.K δ) :=
    ⟨x.moves,fun i => (x.uniform i δ).some,x.geometry.rows δ⟩
  exact {
    X := x.X
    d := x.d
    dec := inferInstanceAs (DecidableEq x.H)
    index := x.index
    nodup := x.nodup
    gen := x.gen
    G := x.G
    K := x.K
    groups := x.groups
    finite := x.finite
    q := x.q
    π := x.π
    e := x.e
    valid := hc
    linked := x.geometry.linked
    gamma := x.gamma
    onto := x.onto
    E := E
    normal := norm
    target := x.groups δ
    accepted := ha
    T := x.K δ
    common := rows }

theorem controlled {x : α → Setting} (h : Given Γ x) (hs : ∀ i, (x i).C.selected = true) :
    Control Γ (fun i => current (x i) (hs i)) :=
  ⟨h.data,fun i => (x i).mask,h.work⟩

end GI.LogSquared.Wide.Wire.ShortBoards
end
