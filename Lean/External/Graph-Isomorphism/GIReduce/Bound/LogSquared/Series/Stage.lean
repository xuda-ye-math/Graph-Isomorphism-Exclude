module

public import GIReduce.Bound.LogSquared.Series.Align

@[expose] public section

/-!
# Assembling the parent matrix and charging one chief step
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

def stage : Dialogue F c w u (Answer H) :=
  let p := K.orbits ρ
  let call := visit D ρ h fee main he r hd K hs next hb M
  .charge fee ((matrix (align D fee (σ := p.action) call)).bind (next p.action p.kernel))

include budget hw hn hr ih in
theorem stage_trace (hpos : 1 ≤ n) (hc : 1 ≤ b) :
    Report f m s (charge A n (i+1) (b+Factor.radix B U ^ 3*b))
      (stage D ρ h fee main he r hd K hs next hb M)
      (Compatible ρ (entries M)) (Matches ρ (entries M)) := by
  let p := K.orbits ρ
  let call := align D fee (σ := p.action) (visit D ρ h fee main he r hd K hs next hb M)
  let grid := matrix call
  have hv := visit_trace D ρ h fee f main he r hd K hs next hb M budget hw hn hr ih
  have ht := align_trace D fee f p.layer _ hv
  have hp := ih p.action p.kernel (grid.run f) (p.count_pos hpos) (p.count_le.trans hn)
  change Report f m s _ (.charge fee (grid.bind (next p.action p.kernel))) _ _
  refine ⟨?_,?_,?_⟩
  · have hx : m.cost f grid ≤ p.count^2*(A^33 + Factor.radix B U*charge A (Factor.radix B U) i b) := by
      apply matrix_bound f call m
      intro a v
      apply (ht a v).1.trans
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right (Size.add budget.two budget.small (le_refl (A^32))) _
    rw [Meter.charge,Meter.bind]
    exact (Nat.add_le_add (Size.up budget.two budget.small (by decide : 32 ≤ 33))
      (Nat.add_le_add hx hp.1)).trans
        (charge_stage (Factor.radix B U) i budget.two hpos p.count_le hc)
  · rw [Query.run,Query.run_bind]
    exact hp.2.1
  intro compat ok
  have chk := (check_bind f (p := grid) (q := next p.action p.kernel)).mp ok
  have e := matrix_exact f call (p.layer.table (entries M))
    (fun a v => (ht a v).2.2 compat) chk.1
  have hy := hp.2.2 (by rw [show entries (grid.run f) = _ from e]; exact p.layer.compatible compat) chk.2
  rw [Query.run,Query.run_bind]
  rw [Exact,show entries (grid.run f) = _ from e,p.layer.solutions] at hy
  exact hy


end GI.LogSquared.Wide.Series
end
