module

public import GIReduce.Bound.LogSquared.VisibleTable.Single

@[expose] public section

/-!
# The first nonabelian piece compares the full primitive table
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
open Factors.FirstLayer
variable (ρ : RightAction H (Fin n)) (hp : ρ.Primitive)
    (hi : μ.ker ≤ D.embed.range) (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k) (hn : n ≤ N) (M : Cells H n)
    (ha : ¬ IsMulCommutative (piece D ρ hp).sub)

include hf in
theorem at_bottom : (μ.comp D.embed).ker ≤ bottom D ρ :=
  hf.trans ρ.toPerm.ker_rangeRestrict.ge

def direct : Dialogue F c w u (Answer H) :=
  run D h fee main he (job D ρ hp ha M) hi (at_bottom D ρ hf) r hd hk (narrow D ρ hp ha hn)

theorem direct_trace (e : OneSided.Envelope R d N) :
    let Q := direct D h fee ρ hp hi hf main he r hd hk hn M ha
    Q.localCost f ≤ Labels.effort r N fee ∧ (Q.requests f).length ≤ Factors.calls r N ∧
      Compact s (Q.run f) ∧ (Compatible ρ (entries M) → Row.Rows (μ.comp D.embed).ker M →
        Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have ht := run_trace D h fee f main he (job D ρ hp ha M) hi (at_bottom D ρ hf) r hd hk
    (narrow D ρ hp ha hn) e le_rfl (hn.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  exact ⟨ht.1,ht.2.1,ht.2.2.1,fun hc hv ok => (ht.2.2.2 hc hv ok).trans (solutions D ρ hp ha M)⟩

end GI.LogSquared.Wide.VisibleTable
end
