module

public import GIReduce.Bound.LogSquared.VisibleTable.Trace

@[expose] public section

/-!
# A primitive action with an abelian first piece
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
open Series GI.ChiefStep
open Factors.FirstLayer
variable (ρ : RightAction H (Fin n)) (hp : ρ.Primitive)
    (hi : μ.ker ≤ D.embed.range) (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k) (hn : n ≤ N) (M : Cells H n)
    (ha : IsMulCommutative (piece D ρ hp).sub) (C : Chain ρ.toPerm.range n ⊥)

def affine : Dialogue F c w u (Answer H) :=
  walk D h fee hi main he r hd hk _ (at_bottom D ρ hf) (affine_narrow D ρ hp hn ha C) ρ
    ρ.toPerm.ker_rangeRestrict.le M

theorem affine_trace (e : OneSided.Envelope R d N) :
    let Q := affine D h fee ρ hp hi hf main he r hd hk hn M ha C
    let W := N^massPower
    Q.localCost f ≤ (workLimit fee r W)^61 ∧
      (Q.requests f).length ≤ (callLimit r W)^61 ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Row.Rows (μ.comp D.embed).ker M →
          Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have hw : N ≤ N^massPower := Nat.le_self_pow (by unfold massPower; omega) _
  have hup := Nat.le_self_pow (by decide : 4 ≠ 0) (N^massPower)
  exact walk_trace D h fee f ρ hi main he r hd hk _ (at_bottom D ρ hf) (affine_narrow D ρ hp hn ha C) hw
    ((mass D ρ hp hn main C).trans hup) e ρ.toPerm.ker_rangeRestrict.le M (positive ρ hp)
    ((hn.trans hw).trans hup)

end GI.LogSquared.Wide.VisibleTable
end
