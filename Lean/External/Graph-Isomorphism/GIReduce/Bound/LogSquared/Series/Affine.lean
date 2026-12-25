module

public import GIReduce.Bound.LogSquared.Series.Trace

@[expose] public section

/-!
# The affine primitive table from an arbitrary chief chain of its image
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

open Factors.FirstLayer
variable (hp : ρ.Primitive) (ha : IsMulCommutative (piece D ρ hp).sub)
    (hn : n ≤ N) (C : Chain ρ.toPerm.range n ⊥) (M : Cells H n)

def affine : Dialogue F c w u (Answer H) :=
  walk D h fee main he r hd _ (affine_narrow D ρ hp hn ha C) ρ
    ρ.toPerm.ker_rangeRestrict.le M

theorem affine_trace :
    let Q := affine D ρ h fee main he r hd hp ha hn C M
    let W := N^massPower
    Q.localCost f ≤ (workLimit fee r W)^61 ∧
      (Q.requests f).length ≤ (callLimit r W)^61 ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have hw : N ≤ N^massPower := Nat.le_self_pow (by unfold massPower; omega) _
  have hup := Nat.le_self_pow (by decide : 4 ≠ 0) (N^massPower)
  exact walk_trace D ρ h fee f main he r hd _ (affine_narrow D ρ hp hn ha C) hw
    ((mass D ρ hp hn main C).trans hup) ρ.toPerm.ker_rangeRestrict.le M (positive ρ hp)
    ((hn.trans hw).trans hup)


end GI.LogSquared.Wide.Series
end
