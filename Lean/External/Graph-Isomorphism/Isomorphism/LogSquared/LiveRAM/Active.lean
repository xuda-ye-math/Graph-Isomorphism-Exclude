module

public import Isomorphism.LogSquared.LiveRAM.Divide

@[expose] public section

/-! # The interval guard always selects the charged active computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z
variable {g : Internal x.d} {H : Frame g} {work calls : ℕ}
    (ht : H.Exact) (q : Item H x.hd) (r : Equations.Request q 0)
    (fee : ℕ) (C : Contracts)

local notation "stage" => childInput (x := x) H ht
open GI.Faithful.Ordinary.Frame.Mixed
open GI.LogSquared.Wide.Active (packets edges base send)
variable (hs : Mixed.Source z.frame H) (hg : g.measure ≤ Cost.extent x.j l ^ 10)
    (hi : Inside (childInput (x := x) H ht) q) (ha : ¬ q.task.topOnly H)
    (hwid : ShortClass.degreePower+1 ≤ l)
    (inc : (packets x.F l x.hd).Inclusion N.X)
    (lin : Active.Linear z (ordinaryCalls N h z) x.hd 0 work calls)
    (tables : Active.TablesAt z c x.hd w u 0 work calls)

include hi in
theorem branches
    (left : ∀ hq v hv hl hr, Supported N h E P f e z extra
      (lin H hs ht hg q hi ha (edges q ha hi main hs ht) hq v hv hl hr)
      (C.linear stage q v hv))
    (right : ∀ hq y hn,
      let mark := GI.LogSquared.Affine.select y (y.orbitRep (q.task.gamma H) (base q y)) main
      Supported N h E P f e z extra
        (Active.perfect go q y hn mark (tables H hs ht hg q hi ha hq y hn)
          (send q ha hi main hs ht hg hwid inc y hn mark) fee)
        (C.perfect stage q y hn)) :
    Supported N h E P f e z extra
      (Active.branches go main hwid inc fee lin tables H hs ht hg q r ha)
      (C.active stage q r) := by
  unfold Active.branches Active.guarded
  dsimp only
  rw [dite_eq_left hi]
  cases r with
  | linear hq v hv hl hr =>
    exact ((left hq v hv hl hr).price (Nat.le_add_right _ fee) le_rfl).charge fee
  | perfect hq y hn => exact (right hq y hn).charge fee

end GI.LogSquared.Wide.Wire.LivePlay
end
