module

public import Isomorphism.LogSquared.TowerRAM.Back
public import Isomorphism.LogSquared.PerfectRAM.Restore

@[expose] public section

/-! # One marked orbit answer including the kernel and right shift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear
open GI.LogSquared.Affine (Marker)
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect (Source Fields)

def Returned (main : GI.CFSG) (e : ℕ) (p : Sweep.Port) (u : ShortPerfect.Source) (i j : u.Orbit)
    (s : Script) (v : u.N.Raw) : Prop :=
  ∃ r : (u.frame main i).Raw, v = u.entry main i j r ∧
    Receipt main .cell e p (Affine.packet (u.localAction main i) (u.equation main i j))
      s (Solvable.reply (u.localAction main i) r)

theorem Grid.returned {t : Setup} (u : Grid t) (ht : u.H.Exact) (m : ℕ)
    (ord : u.q.task.Ordered) (i j : u.nodes) :
    Returned t.main t.e t.port ⟨⟨⟨t.d,t.hd,u.g,u.H,ht,m⟩,u.q,ord,u.ha⟩,u.z,u.hn⟩
      i j (t.port.log (u.call i j)) (u.result i j).data :=
  ⟨u.out i j,u.answer i j,u.record i j⟩

end GI.LogSquared.Wide.Wire.TowerPlay
end
