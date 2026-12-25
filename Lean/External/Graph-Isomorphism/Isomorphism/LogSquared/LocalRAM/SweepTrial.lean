module

public import Isomorphism.LogSquared.LocalRAM.SweepReader
public import Isomorphism.First.Quartic.Ordinary.RowTrial.Panels

@[expose] public section

/-! # Translating the accepted diagonal into a late trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular

structure Desk (e : ℕ) where
  y : Wire.Job
  station : Station y e
  address : y.OrdinaryAt e
  job : Internal y.d
  frame : Frame job
  entry : address.frame.Entry frame

namespace Desk

abbrev port {e : ℕ} (x : Desk e) := x.station.port

variable {e : ℕ} (x : Desk e) (main : GI.CFSG)
    {G Q Y : Type} [Group G] [Group Q] [Group Y] {m s k n t a : ℕ}
    (D : Paired x.port.d m s k n G Q) (data : D.Displayed x.frame a)
    (u v : Perm n) (R : Numbered x.port.d t Y) (dec : Answer G → Answer Y)
    (size : Joined.Small x.y.F e (Trial.call D data u v R dec))

def numbering : Numbered x.port.d m G where
  action := D.cover
  injective := D.faithful
  gens := D.generators
  generated := D.generated
  classBound := data.classBound

def capacity : Room x.port (Early.letters x.y.F) Q :=
  ⟨Early.degree x.y.j e,x.station.fee,
    Joined.capacity main x.address x.entry x.station.space data.top,x.station.space.packets⟩

abbrev solve (z : Trial x.frame a Y t) (h : Joined.Small x.y.F e z) :=
  (Joined.check main x.address x.entry x.station.space x.station.tables x.station.fee z h).body

def ask :=
  let _ := D.faithful.decidableEq
  if ht : D.test = true then
    Focused.Diagonal.run x.port.tables (x.capacity main D data).space x.station.space.packets
      D size.1 data.classBound size.2 ht u v x.station.fee
  else Query.done none

theorem accepted (ok : D.test = true) :
    let _ := D.faithful.decidableEq
    x.ask main D data u v R dec size =
      Focused.Diagonal.run x.port.tables (x.capacity main D data).space x.station.space.packets
        D size.1 data.classBound size.2 ok u v x.station.fee := by
  simp only [ask,dite_eq_left ok]

theorem rejected (bad : ¬ D.test = true) :
    x.ask main D data u v R dec size = Query.done none := by
  simp only [ask,dite_eq_right bad]

theorem decode (empty : dec none = none) :
    x.solve main (Trial.call D data u v R dec) size =
      (x.ask main D data u v R dec size).bind (fun w => .done (GI.Tables.shrink R (dec w))) := by
  by_cases ht : D.test = true
  · simp only [solve,Joined.check,ask,dite_eq_left ht]
    split
    · rfl
    · contradiction
  simp only [solve,Joined.check,ask,dite_eq_right ht,Joined.reject,Query.bind,empty]
  split
  · contradiction
  · rfl

end Desk

end GI.LogSquared.Wide.Wire.Sweep
end
