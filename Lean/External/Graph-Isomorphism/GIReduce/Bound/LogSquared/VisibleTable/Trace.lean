module

public import GIReduce.Bound.LogSquared.VisibleTable.Price

@[expose] public section

/-!
# Both meters control the same computation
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
variable {W : ℕ} {B : Subgroup H} (C : Chain H s B)
    (hj : (μ.comp D.embed).ker ≤ B)
    (hs : C.narrow N) (hw : N ≤ W)
    (hc : C.sizes.prod ≤ W^4) (e : OneSided.Envelope R d N)

include hw hc e in
theorem walk_trace (hb : B ≤ ρ.toPerm.ker) (M : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ W^4) :
    let Q := walk D h fee hi main he r hd hk C hj hs ρ hb M
    Q.localCost f ≤ (workLimit fee r W)^61 ∧
      (Q.requests f).length ≤ (callLimit r W)^61 ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Row.Rows (μ.comp D.embed).ker M →
          Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have hm := e.min.trans hw
  have ht := price D h fee f ρ hi main he r hd hk C hj hs (workReserve fee r hm) hw hc e hb M hpos hn
  have hq := price D h fee f ρ hi main he r hd hk C hj hs (callReserve fee r hm) hw hc e hb M hpos hn
  exact ⟨ht.1,hq.1,ht.2.1,fun h₁ h₂ => ht.2.2 ⟨h₁,h₂⟩⟩

end GI.LogSquared.Wide.VisibleTable
end
