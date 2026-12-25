module

public import GIReduce.Bound.LogSquared.VisibleTable.Align
public import GIReduce.Bound.LogSquared.VisibleTable.Pair

@[expose] public section

/-!
# Passing a stable grid through a complete chief step
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series GI.ChiefStep GI.Faithful.Ordinary.Table.Local
variable (ρ : RightAction H (Fin n)) (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
    {B U : Subgroup H} [B.Normal] [U.Normal] (K : Factor s B U)
    (hj : (μ.comp D.embed).ker ≤ B)
    (hs : ¬ IsMulCommutative (sectionGroup B U) → Factor.ShortPower B U N)
    (next : Series.Solver F c w u U) (hb : B ≤ ρ.toPerm.ker) (M : Cells H n)
variable {W A i b : ℕ} {meter : Meter} (budget : Reserve meter r W fee A)
    (hw : N ≤ W) (hn : n ≤ W^4) (hr : Factor.radix B U ≤ W^4)
    (ih : Metered f (μ.comp D.embed).ker meter s W A i b next)
    (e : OneSided.Envelope R d N)

def stage : Dialogue F c w u (Answer H) :=
  let p := K.orbits ρ
  let call := visit D h fee ρ hi main he r hd hk K hj hs next hb M
  .charge fee ((matrix (align D fee (σ := p.action) call)).bind (next p.action p.kernel))

include budget hw hn hr ih e in
theorem stage_trace (hpos : 1 ≤ n) (hc : 1 ≤ b) :
    Report f meter s (charge A n (i+1) (b+Factor.radix B U ^ 3*b))
      (stage D h fee ρ hi main he r hd hk K hj hs next hb M)
      (Compatible ρ (entries M) ∧ Row.Rows (μ.comp D.embed).ker M) (Matches ρ (entries M)) := by
  let p := K.orbits ρ
  let call := align D fee (σ := p.action) (visit D h fee ρ hi main he r hd hk K hj hs next hb M)
  let grid := matrix call
  have hv := visit_trace D h fee f ρ hi main he r hd hk K hj hs next hb M budget hw hn hr ih e
  have ht := align_trace D fee f p.layer _ hv
  have hp := ih p.action p.kernel (grid.run f) (p.count_pos hpos) (p.count_le.trans hn)
  change Report f meter s _ (.charge fee (grid.bind (next p.action p.kernel))) _ _
  refine ⟨?_,?_,?_⟩
  · have hx : meter.cost f grid ≤ p.count^2*(A^33 + Factor.radix B U*charge A (Factor.radix B U) i b) := by
      apply matrix_bound f call meter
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
  have hy := hp.2.2 (by
    unfold Row.Rows
    rw [show entries (grid.run f) = _ from e]
    exact ⟨p.layer.compatible compat.1,compat.2.layer p.layer (hj.trans hb)⟩) chk.2
  rw [Query.run,Query.run_bind]
  rw [Exact,show entries (grid.run f) = _ from e,p.layer.solutions] at hy
  exact hy

end GI.LogSquared.Wide.VisibleTable
end
