module

public import Isomorphism.LogSquared.RelativeRAM.Series.Node

@[expose] public section

/-! # An input-computable bound on the number of stack visits -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

theorem degree (x : Fiber) : x.s + 1 ≤ allowance x :=
  x.env.degree.trans (capacity x)

namespace Node
variable {x : Fiber} (u : Node x)

theorem fuel_le : u.fuel ≤ allowance x ^ 61 := by
  have := x.D.finite
  have h₂ : 2 ≤ allowance x := le_trans (by decide : 2 ≤ 16) (minimum x)
  have hdg := (Nat.le_succ _).trans (degree x)
  have hdepth : u.C.depth + 1 ≤ allowance x ^ 3 :=
    Size.add h₂ ((u.C.depth_le x.D).trans (Nat.pow_le_pow_left hdg 2))
      (Nat.one_le_pow _ _ (by omega))
  have hsq : u.n^2 ≤ allowance x ^ 8 := by
    rw [show 8 = 4 * 2 from rfl,Nat.pow_mul]
    exact Nat.pow_le_pow_left u.rows _
  exact Size.mul hsq (Size.mul (Size.mul hdepth (u.C.price u.product))
    (le_refl (allowance x ^ 34)))

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

theorem reply_le : (x.result (u.solve main he r hd)).length ≤ allowance x ^ 8 := by
  have h₂ := le_trans (by decide : 2 ≤ 16) (minimum x)
  apply Tables.Size.cell h₂ (degree x)
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (a.generators.map _).length ≤ _
  rw [List.length_map]
  exact Size.up h₂ ((u.short main he r hd a ha).trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans (degree x)) 2)) (by decide)

end Node

end GI.LogSquared.Wide.Wire.RelativeCascade
end
