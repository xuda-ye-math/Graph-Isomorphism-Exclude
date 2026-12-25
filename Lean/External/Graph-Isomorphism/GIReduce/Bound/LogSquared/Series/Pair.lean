module

public import GIReduce.Bound.LogSquared.Series.Visit

@[expose] public section

/-!
# The cost and solution set of an aligned parent pair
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
    (r : Rates) (hd : 5 ≤ d) {B U : Subgroup H} [B.Normal] [U.Normal]
    (K : Factor s B U)
    (hs : ¬ IsMulCommutative (sectionGroup B U) → Factor.ShortPower B U N)
    (next : Solver F c w u U) (hb : B ≤ ρ.toPerm.ker) (M : Cells H n)
variable {W A i b : ℕ} {m : Meter} (budget : Reserve m r W fee A)
    (hw : N ≤ W) (hn : n ≤ W^4) (hr : Factor.radix B U ≤ W^4)
    (ih : Metered f m s W A i b next)

include budget hw hn hr ih in
theorem visit_trace (a : Fin (K.orbits ρ).count) (v : H) :
    let p := K.orbits ρ
    let l := Factor.radix B U
    Report f m s (A^32+l*charge A l i b)
      (visit D ρ h fee main he r hd K hs next hb M a v)
      (Compatible ρ (entries M)) (p.layer.table (entries M) a (p.action.act a v)) := by
  let := K.membership D
  dsimp only [visit]
  split
  · rename_i ha
    let L := K.lifts D
    have hl : Factor.radix B U = L.reps.length := by
      rw [Factor.radix,ite_eq_left ha,L.length]
    rw [hl] at hr ⊢
    have hi (y : Cells H L.reps.length) := ih L.action L.kernel y L.positive hr
    refine ⟨abelian_bound D h fee f _ L a M v _ budget hr (fun y => (hi y).1),
      abelian_short D h fee f _ _ _ _ _ _,?_⟩
    exact fun hc => abelian_exact D h fee f _ L a M v _ hb hc (fun y => (hi y).2.2)
  rename_i ha
  have ht := Factors.run_trace D h main he (Job.ofFactor K ha ρ hb a v M) f r hd (hs ha)
    fee hw hn
  have hc := (m.bound f ht.1 ht.2.1).trans budget.merge
  exact ⟨hc.trans ((Nat.le_self_pow (by decide : 32 ≠ 0) _).trans
    (Nat.le_add_right _ _)),ht.2.2⟩


end GI.LogSquared.Wide.Series
end
