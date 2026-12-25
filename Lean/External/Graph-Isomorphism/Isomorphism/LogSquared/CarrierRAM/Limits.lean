module

public import Isomorphism.LogSquared.CarrierRAM.Reuse
public import Isomorphism.LogSquared.CoreRAM.Fits
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Response

@[expose] public section

/-! # Length envelopes at the short extent, before dispatch tags -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula


def vectorPower := 10*39*12
def chartPower := 10*13*12

def reads (N : ℕ) := input vectorPower chartPower N
def writes (N : ℕ) := output vectorPower chartPower N

def Within {α : Type} (N : ℕ) (p : Jobs.Packet α) (v : α) :=
  p.word.length ≤ reads N ∧ (p.output v).length ≤ writes N

theorem power (j : Internal d) (e : ℕ) :
    (size j e)^12 = (Cost.extent j e)^vectorPower := by
  rw [size,vectorPower,pow_mul,pow_mul]

open GI.Vector.Homogeneous GI.LogSquared.CoreRAM
variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem fits_at (main : GI.CFSG) (A : Relative N u w v)
    (hn : N.Bounds (size j e)) (hr : A.roots.length ≤ (size j e)^12)
    (path : Track.Reaches R e A.profile) (x y : N.V) :
    Jobs.Transport.Fits (query j A x y) ((Cost.extent j e)^vectorPower) := by
  rw [← power]
  exact fits main A hn hr path x y

theorem vector (main : GI.CFSG) (A : Relative N u w v)
    (hn : N.Bounds (size j e)) (hr : A.roots.length ≤ (size j e)^12)
    (path : Track.Reaches R e A.profile) (x y : N.V) (r : N.Raw)
    (small : GI.Tables.Compact (Fintype.card P) r) :
    Within (Cost.extent j e) (Jobs.vectorPacket N A j.measure x y) r := by
  have bound := fits_at main A hn hr path x y
  exact ⟨bound.length.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    vector_size (v := chartPower) _ bound _ small⟩

theorem chart (q : Jobs.ChartRAM.Query) {n : ℕ}
    (hq : Jobs.ChartRAM.Fits q ((n^chartPower)^8)) (r : q.r.Reply)
    (small : GI.Tables.Compact q.n r) :
    Within n (Jobs.chartPacket q.C q.L q.B q.top q.measure q.copies q.r) r :=
  ⟨hq.length.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    chart_size (u := vectorPower) q hq _ small⟩

end GI.LogSquared.Wide.VectorEntry.Carrier
end
