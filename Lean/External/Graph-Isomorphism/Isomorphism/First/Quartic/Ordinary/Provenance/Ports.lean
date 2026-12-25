module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Provenance.Anchor
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Pointwise
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Call

@[expose] public section

/-!
# Kernel lifts through ordinary exits

A reached target has no recursive child. Otherwise the one child
is the very frame recorded in the port. Numeric repricing and
answer adaptation do not change the port or its trace.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Site

variable (a : Site) (extra : a.L.X.Job → Prop)

def Aligned (v : List (a.B.Child a.node)) : Prop :=
  ∀ y ∈ v, Anchor a.R a.e (X := a.L.X) extra (a.B.next a.node y)

def Preserves {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (g : Branch.Fragment a.go α ok guard mass eqns work calls) : Prop :=
  a.Aligned extra (g.visits a.f)

theorem port_aligned {v : Internal a.d} (G : Frame v) (h : a.y.frame.OrdinaryEdge G a.t.a)
    (hp : FrameTable.Pointwise G) :
    a.Aligned extra [(a.y.childPort a.h.paths a.L.X G h).child] := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact hp

theorem upper_preserves {v : Internal a.d} (G : Frame v) {n : ℕ}
    (e : a.y.frame.UpperEdge G n) (h : n ≤ 4) (hp : FrameTable.Pointwise G) :
    a.Preserves extra (Raised.upper a.go (a.S.scope a.h.paths a.y) (a.S.kit a.j).grant
      (a.S.ports a.h.paths a.y a.L.X) G e h) := by
  unfold Preserves Raised.upper
  simp only [Branch.Fragment.price]
  unfold Raised.route
  split
  · exact fun _ hy => (List.not_mem_nil hy).elim
  · rename_i hn
    exact a.port_aligned extra G ((.upper G e h hn : a.y.frame.Transfer a.y.exact a.hd).edge
      a.S.order a.S.models a.S.estimates) hp

end Site

namespace Comparison.Call

variable {a : Site} (x : Call a) (extra : a.L.X.Job → Prop)

theorem preserves (hp : FrameTable.Pointwise x.G) :
    a.Preserves extra x.branch := by
  unfold Site.Preserves branch Raised.route
  split
  · exact fun _ hy => (List.not_mem_nil hy).elim
  · rename_i hn
    exact a.port_aligned extra x.G (x.edge hn) hp

end Comparison.Call

end GI.Quartic.OrdinaryRAM.Regular
