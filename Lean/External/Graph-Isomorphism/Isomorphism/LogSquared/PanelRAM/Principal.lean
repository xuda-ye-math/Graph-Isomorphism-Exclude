module

public import Isomorphism.LogSquared.PanelRAM.PrincipalSource

@[expose] public section

/-! # Locate a successful probe in the preliminary state -/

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
variable (v : Wide.Principal.Packet h.x.F e h.x.hd)
    (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (hy : v.item.task.LinearFits v.frame v.item.inside v.live y)
    (path : Track.Reaches h.x.F e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (hb : Stages.ProbeValid v b)

set_option maxHeartbeats 2300000 in
def probe : Location h := by
  let q := v.item.task
  let F := v.frame
  let u := v.item.inside
  let a := v.live
  let he := v.exact
  let D := q.orbitProjection F
  exact {
    n := (q.principalChart F u a).width
    s := F.degree
    H := q.PrincipalCover F u a
    Q := (q.top F).range
    I := q.Label F
    C := q.principalDirect F u a he b
    L := q.principalLayout F u a he b
    mask := q.principal_masked F u a he b
    B := q.principalGenerators F u a
    copies := (q.gamma F).length
    r := y
    M := q.principalLifts F u a he b y
    kernel := rfl
    nodup := q.typeList_nodup F
    data := principal_source h v b y
    G := _
    K := q.TypeGroup F
    q := q.principalInterpret F u a
    π := D.top q.leaf.frame.action
    iso := D.kernelProduct q.leaf.frame.action
    cut := q.principal_cut F u a he b hb
    geometry := q.principal_geometry F u a he b hb
    gamma := q.principal_class F he
    onto := D.top_onto q.leaf.frame.action
    moves := q.principal_moves F
    uniform := image_iso q.leaf.simple
    U := q.orbitNumbered F he
    top := rfl
    width := q.multiplicity F a (q.baseType F) * F.slotWidth
    hw := q.principal_bounded F u a he b
    v := q.typeWeight F
    adm := q.type_admissible F
    pos := (q.principal_pos F).trans_eq (q.total_mass F).symm
    node := .inr (.inr (.inl (Stages.replace v (.preliminary b y hy) path)))
    reach := path
    label := rfl
    gate := q.principalGate F u a b y
    full := fun hg => hg.2.2
    normalized := fun hg => hg.2.1 }

end GI.LogSquared.Wide.Wire.Payload.Panel
end
