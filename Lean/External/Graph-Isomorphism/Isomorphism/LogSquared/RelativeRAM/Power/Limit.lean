module

public import Isomorphism.LogSquared.RelativeRAM.Power.Images

@[expose] public section

/-! # One scale for trivial and nontrivial local images -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

namespace Diagram
variable (v : Diagram)

abbrev scale := (Scales.mk v.x.X.d).P
abbrev limit := (v.n+2)^(CFSG.Scale.outerPower+1) * v.scale^Star.imagePower
abbrev tag (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index) := (v.atLevel j).blank.tag a

theorem positive : 0 < v.limit :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Scales.mk v.x.X.d).P_pos)

theorem bound (main : GI.CFSG) (real : v.F.Genuine v.ρ)
    (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index) :
    Nat.card (v.tag j a).child.action.toPerm.range ≤ v.limit := by
  by_cases big : 1 < v.F.width v.ρ a
  · exact v.F.local_order v.ρ a main real (port v.x).classBound
      v.hf v.hr big le_rfl
  have one : v.F.width v.ρ a = 1 := le_antisymm (Nat.le_of_not_gt big) (v.F.width_pos v.ρ a)
  have small (n : ℕ) (e : n = 1) (S : Subgroup (Perm n)) : Nat.card S ≤ 1 := by
    subst n
    exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩).le
  exact (small _ one _).trans v.positive

end Diagram

open GI.RAM.First.Quartic
variable {v : α → Diagram}

theorem limit_num (n : Num Γ (fun i => (v i).n)) (scale : Num Γ (fun i => (v i).scale)) :
    Num Γ (fun i => (v i).limit) :=
  (Cap.fixed_power (n.add (Num.const _ 2)) (CFSG.Scale.outerPower+1)).mul
    (Cap.fixed_power scale Star.imagePower)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
