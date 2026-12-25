module

public import GIReduce.Bound.LogSquared.Factors.Minimal

@[expose] public section

/-!
# Matching the entire primitive table from the first nonabelian piece
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

namespace FirstLayer
open GI.Service GI.ChiefStep
variable (hp : ρ.Primitive)

variable (ha : ¬ IsMulCommutative (piece D ρ hp).sub)

include hp in
theorem positive : 0 < n := by
  obtain ⟨i,_,_⟩ := hp.nontrivial.exists_pair_ne
  exact Nat.zero_lt_of_lt i.isLt

def job (M : Cells H n) : Job s H :=
  Job.ofFactor (lifted D ρ hp ha) (nonabelian D ρ hp ha) ρ ρ.toPerm.ker_rangeRestrict.le
    ⟨0,OrbitLayer.count_pos _ (positive ρ hp)⟩ 1 M

theorem solutions (M : Cells H n) :
    (job D ρ hp ha M).solutions = Matches ρ (entries M) :=
  OrbitLayer.complete ((lifted D ρ hp ha).orbits ρ) (on_rows D ρ hp) _ _ _

variable {S} (h : Labels.Margin S F c w u N) (main : GI.CFSG)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hn : n ≤ N)
    (M : Cells H n) (fee : ℕ) (f : Inputs F c w u)

def direct : Dialogue F c w u (Answer H) :=
  run D h main he (job D ρ hp ha M) r hd (narrow D ρ hp ha hn) fee

theorem direct_trace :
    let Q := direct D ρ hp ha h main he r hd hn M fee
    Q.localCost f ≤ Labels.effort r N fee ∧ (Q.requests f).length ≤ calls r N ∧
      Compact s (Q.run f) ∧ (Compatible ρ (entries M) → Checks f Q →
        Exact (Q.run f) (Matches ρ (entries M))) := by
  have ht := run_trace D h main he (job D ρ hp ha M) f r hd (narrow D ρ hp ha hn) fee le_rfl
    (hn.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  exact ⟨ht.1,ht.2.1,ht.2.2.1,fun hc ok => (ht.2.2.2 hc ok).trans (solutions D ρ hp ha M)⟩

end FirstLayer

end GI.LogSquared.Wide.Factors
end
