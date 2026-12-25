module

public import GIReduce.Bound.LogSquared.VisibleTable.Visit

@[expose] public section

/-!
# Charging a pair with a visible lower endpoint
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

include budget hw hn hr ih e in
theorem visit_trace (a : Fin (K.orbits ρ).count) (v : H) :
    let p := K.orbits ρ
    let l := Factor.radix B U
    Report f meter s (A^32+l*charge A l i b)
      (visit D h fee ρ hi main he r hd hk K hj hs next hb M a v)
      (Compatible ρ (entries M) ∧ Row.Rows (μ.comp D.embed).ker M)
      (p.layer.table (entries M) a (p.action.act a v)) := by
  let := K.membership D
  dsimp only [visit]
  split
  · rename_i ha
    let Y := K.lifts D
    have hl : Factor.radix B U = Y.reps.length := by
      rw [Factor.radix,ite_eq_left ha,Y.length]
    rw [hl] at hr ⊢
    have recs (y : Cells H Y.reps.length) := ih Y.action Y.kernel y Y.positive hr
    refine ⟨abelian_bound D h fee f hi _ Y a M v _ budget hr (fun y => (recs y).1),
      abelian_short D h fee f hi _ _ _ _ _ _,?_⟩
    exact fun hc => abelian_exact D h fee f hi _ Y a M v _ hb hc.1 (hj.trans hb)
      (hj.trans (K.chief.strict.le.trans Y.kernel)) hc.2 (fun y h₁ h₂ => (recs y).2.2 ⟨h₁,h₂⟩)
  rename_i ha
  have ht := run_trace D h fee f main he (Job.ofFactor K ha ρ hb a v M) hi hj r hd hk (hs ha)
    e hw hn
  have hc := (meter.bound f ht.1 ht.2.1).trans budget.merge
  exact ⟨hc.trans ((Nat.le_self_pow (by decide : 32 ≠ 0) _).trans
    (Nat.le_add_right _ _)),ht.2.2.1,fun hy => ht.2.2.2 hy.1 hy.2⟩

end GI.LogSquared.Wide.VisibleTable
end
