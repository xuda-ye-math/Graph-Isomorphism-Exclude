module

public import Isomorphism.LogSquared.WideRAM.Gate
public import Isomorphism.First.Quartic.Ordinary.Order.Width
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Whole-frame allowance without constructing the series

For one slot the mean is the entire quotient logarithm. Use the two
binary order computations already available on a permutation cover.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

variable {j : ∀ i, Internal (d i)}

theorem whole_mean {n : ℕ} (x : Internal n) (h : 5 ≤ n) :
    (whole x).meanCount h = Nat.clog 2 x.base.order := by
  rw [Frame.meanCount_eq,Frame.mean,show (whole x).m = 1 from rfl,Nat.div_one,
    TopBase.order_eq]
  change (whole x).kernelLog = x.logOrder
  refine le_antisymm ?_ ?_
  · have hm := (whole x).kernelLog_bound
    rw [whole_max, show (whole x).m = 1 from rfl, one_mul] at hm
    exact hm
  · have hm := (whole x).logOrder_bound
    rw [whole_top,zero_add] at hm
    exact hm

theorem allowance_num (c : Rules) (h : ∀ i, 5 ≤ d i) (hd : Num Γ d)
    (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => Origin.allowance (whole (j i)) c (h i)) := by
  obtain ⟨hs,gen,rel⟩ := cover_data (j := j) hw
  have hm := GI.Quartic.Large.Linear.Engine.Order.top (fun i => (j i).base) hs gen rel
  have hl := Cap.log_num ((Num.const Γ 16).add hw.length)
  have hb := Cap.fixed_power (hd.add (Num.const Γ 2)) c.base.param
  have hs' := Cap.fixed_power (hl.add (Num.const Γ 1)) c.base.size
  exact ((hm.add (Num.const Γ 1)).mul (hb.mul hs')).congr fun i => by
    rw [Origin.allowance,whole_mean]
    rfl

end GI.LogSquared.Wide.Wire
end
