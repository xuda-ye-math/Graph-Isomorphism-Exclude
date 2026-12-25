module

public import Isomorphism.LogSquared.SeriesRAM.Follow

@[expose] public section

/-! # One recursive request per target of an abelian section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Cascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

namespace Section
variable {x : Fiber} (v : Section x)

abbrev abelian := IsMulCommutative (sectionGroup v.B v.U)
abbrev L := v.K.lifts x.D

theorem width (ha : v.abelian) : v.radix = v.L.reps.length := by
  rw [radix,Tables.Fixed.Factor.radix,ite_eq_left ha,v.L.length]

theorem span (ha : v.abelian) : v.L.reps.length ≤ allowance x ^ 4 :=
  (v.width ha).symm.le.trans (max_le_iff.mp v.cut).1

variable (a : Fin v.p.count) (g : x.H) (i : v.L.Index)

abbrev start :=
  let _ := v.K.membership x.D
  Series.prepare x.D x.h x.fee v.p v.L a v.M (OrbitLayer.target v.L g i)

def lower (ha : v.abelian) :=
  let _ := v.K.membership x.D
  v.follow v.L.action v.L.kernel (x.X.output (v.start a g i)) v.L.positive (v.span ha)

theorem lower_ok (ha : v.abelian) : Descends v.node (v.lower a g i ha) := by
  let _ := v.K.membership x.D
  exact v.shorter v.L.action v.L.kernel _ v.L.positive (v.span ha)
    (Series.prepare_short x.D x.h x.fee x.X.f v.p v.L a v.M (OrbitLayer.target v.L g i))

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

abbrev trial (ha : v.abelian) :=
  let _ := ha
  let _ := v.K.membership x.D
  Series.trial x.D x.h x.fee v.p v.L a v.M g (v.next main he r hd v.L.action v.L.kernel) i

def trialCalls (ha : v.abelian) : List Call :=
  outside (x.X.log (v.start a g i)) ++ [child main he r hd (v.lower a g i ha)]

theorem trial_log (ha : v.abelian) :
    x.X.log (v.trial a g i main he r hd ha) =
      x.X.log (v.start a g i) ++ x.X.log ((v.lower a g i ha).solve main he r hd) := by
  dsimp only [trial,Series.trial]
  rw [Sweep.Port.log_bind,Sweep.Port.log_bind]
  exact congrArg (_ ++ ·) (List.append_nil _)

theorem trial_ledger (ha : v.abelian) :
    Ledger main he r hd v.node (x.X.log (v.trial a g i main he r hd ha))
      (v.cost v.radix) (v.trialCalls a g i main he r hd ha) := by
  rw [v.trial_log a g i main he r hd ha]
  have h := Ledger.one (main := main) (he := he) (r := r) (hd := hd) (v.lower_ok a g i ha)
  have hv : (v.lower a g i ha).fuel = v.cost v.radix := by rw [v.width ha]; rfl
  rw [hv] at h
  simpa only [Nat.zero_add,trialCalls] using
    (Ledger.emit (s := x.X.log (v.start a g i)) (n := 0)).append h

end Section

end GI.LogSquared.Wide.Wire.Cascade
end
