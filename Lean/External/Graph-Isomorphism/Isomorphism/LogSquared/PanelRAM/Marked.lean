module

public import Isomorphism.LogSquared.PanelRAM.MarkedSource

@[expose] public section

/-! # A located orbit chart retains exactly the chosen marks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types
open GI.Abelian.Types.Masking GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Types
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable (h : Host e)
variable (v : Active.Packet h.x.F e h.x.hd)

set_option maxHeartbeats 2100000 in
def orbit : Location h := by
  let q := v.item.task
  let F := v.frame
  let w := v.seed
  let m := v.mark
  let p := v.nonprincipal
  let D := q.orbitStructure F w p
  exact {
    n := Active.degree v.item w m
    s := F.degree
    H := Active.Cover v.item w m
    Q := (q.top F).range
    I := q.OrbitRows F w
    C := Active.presentation v.item w m
    L := Active.layout v.item w m
    mask := Active.masked v.item w m
    B := v.numbered.gens
    copies := (q.gamma F).length
    r := v.request
    M := Active.chartLifts v.item w m v.request
    kernel := rfl
    nodup := List.nodup_finRange _
    data := marked_source h v
    G := _
    K := q.OrbitFamily F w
    q := Active.interpret v.item w p m
    π := D.top
    iso := D.product
    cut := Active.cut v.item w p m
    geometry := Active.geometry v.item v.live w p m
    gamma := q.orbitStructure_class F w p v.exact
    onto := D.top_onto
    moves := q.orbit_moves F w p
    uniform := q.orbit_uniform F w p
    U := q.orbitNumbered F v.exact
    top := rfl
    width := Active.degree v.item w m
    hw := Active.layout_bounded v.item w m
    v := q.orbitWeight F w
    adm := q.orbit_admissible F w p v.live
    pos := q.orbitMass_pos F w p v.live
    node := .inr (.inl v)
    reach := v.path
    label := rfl
    gate := Active.guard v.item w p m v.request
    full := fun _ => Active.full v.item w p m v.request
    normalized := fun hg => hg }

end GI.LogSquared.Wide.Wire.Payload.Panel
end
