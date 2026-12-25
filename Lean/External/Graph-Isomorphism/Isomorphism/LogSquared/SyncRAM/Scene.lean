module

public import Isomorphism.LogSquared.SyncRAM.Trial
public import Isomorphism.LogSquared.PanelRAM.Relay

@[expose] public section

/-! # Separate the synchronized comparison from the attachment that requested it -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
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
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

structure Budget (h : Host e) where
  a : ℕ
  work : ℕ
  calls : ℕ
  ordinary : Track.returnCost h.x.j e a + h.fee + h.fee ≤ work
  room : Selected.cost (Early.degree h.x.j e) h.fee h.work ≤ work
  one : 1 ≤ calls
  count : Focused.Route.count (Early.degree h.x.j e) (Early.degree h.x.j e) h.calls ≤ calls

structure Scene (h : Host e) where
  n : ℕ
  s : ℕ
  H : Subgroup (Perm n)
  Q : Subgroup (Perm s)
  I : Type
  [dec : DecidableEq I]
  [index : Fintype I]
  C : Cover.Chart H Q I n
  L : C.Layout
  B : List H
  copies : ℕ
  r : GI.Abelian.Preliminary.Request H
  nodup : C.rows.Nodup
  gen : listGroup B = ⊤
  mask : (Jobs.ChartRAM.Query.ofChart C L B Q.subtype h.x.j.measure copies r).MaskSpec
  G : Type
  [group : Group G]
  K : I → Type
  [groups : ∀ i, Group (K i)]
  [finite : ∀ i, Finite (K i)]
  q : H →* G
  π : G →* Q
  iso : π.ker ≃* (∀ i, K i)
  valid : C.Valid q π iso
  action : C.view.ρ.toPerm = H.subtype
  degree : s ≤ n
  linked : L.Linked valid
  masked : L.Masked
  gamma : GammaHat h.x.d G
  onto : Function.Surjective π
  moves : Moves π iso
  uniform : ∀ i j, Nonempty (K i ≃* K j)
  U : Numbered h.x.d s Q
  top : U.action = Q.subtype
  clip : C.EmptyClip
  w : ℕ
  hw : L.Bounded w s
  v : I → ℕ
  adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)
  pos : 1 ≤ total v
  node : h.tree.Node
  reach : Track.Reaches h.x.F e (state K v Q w n s)
  label : h.tree.label node = (state K v Q w n s).label
  small : total v ≤ 2 * h.x.F.maxLog
  mass : h.tree.mass node = total v
  gate : Prop
  full : gate → listGroup C.invisible ≤ listGroup r.second.generators
  normalized : gate →
    (Match.side q (firstCopy r)).map π = (Match.side q r.second).map π ∧
    (firstCopy r).rep = 1 ∧ π (q r.second.rep) = 1
  finish : GI.Tables.Answer H → h.tree.Reply node
  sound : gate → ∀ z, (Test.mk (firstCopy r) r.second).Correct z → h.tree.Good node (finish z)

attribute [instance] Scene.dec Scene.index Scene.group Scene.groups Scene.finite

variable {h : Host e}
namespace Scene
variable (y : Scene h)

def x : Jobs.AttachRAM.Trial where
  d := h.x.d
  hd := h.x.hd
  measure := h.x.j.measure
  n := y.n
  s := y.s
  H := y.H
  Q := y.Q
  I := y.I
  C := y.C
  L := y.L
  B := y.B
  copies := y.copies
  r := y.r
  nodup := y.nodup
  gen := y.gen
  mask := y.mask
  G := y.G
  K := y.K
  q := y.q
  π := y.π
  e := y.iso
  valid := y.valid
  action := y.action
  degree := y.degree
  linked := y.linked
  masked := y.masked
  gamma := y.gamma
  onto := y.onto
  moves := y.moves
  uniform := y.uniform
  U := y.U
  top := y.top

abbrev go := h.P.recall y.node

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
