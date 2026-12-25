module

public import Isomorphism.LogSquared.PanelRAM.Frame

@[expose] public section

/-! # One parameterization of the marked and the principal charts -/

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

structure Location (h : Host e) where
  n : ℕ
  s : ℕ
  H : Subgroup (Perm n)
  Q : Subgroup (Perm s)
  I : Type
  [dec : DecidableEq I]
  [index : Fintype I]
  C : Cover.Chart H Q I n
  L : C.Layout
  mask : L.Masked
  B : List H
  copies : ℕ
  r : GI.Abelian.Preliminary.Request H
  M : Lifts C.top r.left
  kernel : M.kernel = Lifts.kernelList H.subtype Q.subtype C.top r.first
  nodup : C.rows.Nodup
  data : (Jobs.ChartRAM.Query.ofChart C L B Q.subtype h.x.j.measure copies r).Source
  G : Type
  [group : Group G]
  K : I → Type
  [groups : ∀ i, Group (K i)]
  [finite : ∀ i, Finite (K i)]
  q : H →* G
  π : G →* Q
  iso : π.ker ≃* (∀ i, K i)
  cut : C.Cut q π iso C.relations
  geometry : cut.Geometry L
  gamma : GammaHat h.x.d G
  onto : Function.Surjective π
  moves : Moves π iso
  uniform : ∀ i j, Nonempty (K i ≃* K j)
  U : Numbered h.x.d s Q
  top : U.action = Q.subtype
  width : ℕ
  hw : L.Bounded width s
  v : I → ℕ
  adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)
  pos : 1 ≤ total v
  node : h.tree.Node
  reach : Track.Reaches h.x.F e (state K v Q width n s)
  label : h.tree.label node = (state K v Q width n s).label
  gate : Prop
  full : gate → r.Full q
  normalized : gate → r.Normalized q π iso

attribute [instance] Location.dec Location.index Location.group Location.groups Location.finite

namespace Location
variable {h : Host e} (y : Location h)
abbrev setting := Setting.ofCut y.C y.L y.B h.x.j.measure y.copies y.r y.M y.kernel y.nodup
  y.data y.cut y.geometry y.gamma y.onto y.moves y.uniform y.U y.top

abbrev go := h.P.recall y.node
abbrev TestAt := GI.Abelian.Preliminary.Stage y.H y.H y.H
abbrev Pair := GeneratorCoset (y.H × y.H)
abbrev first := y.C.firstTest y.r y.M
abbrev Start := Stages.FirstStep y.C y.q y.gate y.go
abbrev twin (hs : y.C.selected = true) := Twin.mk y.setting hs

end Location

end GI.LogSquared.Wide.Wire.Payload.Panel
end
