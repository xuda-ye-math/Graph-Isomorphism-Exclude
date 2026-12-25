module

public import GIReduce.Bound.LogSquared.Series.Budgets

@[expose] public section

/-!
# The same dialogue meets both bounds for every reply stream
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

variable {W : ℕ} {B : Subgroup H} (C : Chain H s B) (hs : C.narrow N)
    (hw : N ≤ W) (hc : C.sizes.prod ≤ W^4)

include hw hc in
theorem walk_trace (hb : B ≤ ρ.toPerm.ker) (M : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ W^4) :
    let Q := walk D h fee main he r hd C hs ρ hb M
    Q.localCost f ≤ (workLimit fee r W)^61 ∧
      (Q.requests f).length ≤ (callLimit r W)^61 ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have hm := h.fits.min.trans hw
  have ht := price D ρ h fee f main he r hd C hs (workReserve fee r hm) hw hc hb M hpos hn
  have hq := price D ρ h fee f main he r hd C hs (callReserve fee r hm) hw hc hb M hpos hn
  exact ⟨ht.1,hq.1,ht.2⟩


end GI.LogSquared.Wide.Series
end
