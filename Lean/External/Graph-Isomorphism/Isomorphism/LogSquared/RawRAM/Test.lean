module

public import Isomorphism.LogSquared.RawRAM.LeafRule
public import GIReduce.Bound.LogSquared.Equations.Residual
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.View
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Screen

@[expose] public section

/-! # Binary size test for a simple affine task -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Equations (Fits)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route (summary)
open GI.LogSquared.Wide

variable {ι : Type} {B : ι → Pass.Policy}

namespace Call

variable (c : Call B)
abbrev job := item c.v c.q
abbrev cap := Equations.cap c.v.x.j c.v.x.hd
abbrev screen := Equations.screen c.job
abbrev fits (k : ℕ) := Fits c.job k

end Call

variable {extra : α → Bits} (c : α → Call B)

variable (h : Data Γ (fun i => (c i).v) extra) (hw : Word Γ (fun i => (c i).input))

include h hw in
theorem test (k : ℕ) : Num Γ (fun i => bit ((c i).fits k)) := by
  have hv := GI.RAM.First.Quartic.Inflation.Affine.Data.read
    (M := fun i => (c i).q.frame) (u := fun i => cover (c i).q.frame)
    (x := fun i => (c i).q.job) hw
  have e := First.Cap.fixed_power
    ((h.given.degree.add (Num.const Γ 2)).add (First.Cap.log_num h.size)) k
  have a := RAM.Quartic.Binary.pow (RAM.Quartic.Binary.ofNum hv.prime) hv.dimension
  have b := RAM.Quartic.Binary.pow (RAM.Quartic.Binary.ofNum (Num.const Γ 2)) e
  apply (RAM.Quartic.Binary.le a b).congr
  intro i
  exact congrArg bit (propext (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).symm)

include h in
theorem cap_num (scale : Num Γ (fun i => (Scales.mk (c i).v.x.d).P)) :
    Num Γ (fun i => (c i).cap) := by
  apply (scale.mul (h.size.add (Num.const Γ 2))).congr
  intro i
  simp only [Call.cap,Equations.cap,LogSquaredBudget,Nat.one_mul,pow_one]
  rfl

end GI.LogSquared.Feedback.RawPlay
end
