module

public import GIReduce.Bound.LogSquared.VisibleTable.Walk

@[expose] public section

/-!
# The series costs a fixed power of each reserve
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
variable {W A : ℕ} {meter : Meter} {B : Subgroup H} (C : Chain H s B)
    (hj : (μ.comp D.embed).ker ≤ B)
    (hs : C.narrow N) (budget : Reserve meter r W fee A) (hw : N ≤ W)
    (hc : C.sizes.prod ≤ W^4) (e : OneSided.Envelope R d N)

include budget hw hc e in
theorem price (hb : B ≤ ρ.toPerm.ker) (M : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ W^4) :
    Report f meter s (A^61) (walk D h fee hi main he r hd hk C hj hs ρ hb M)
      (Compatible ρ (entries M) ∧ Row.Rows (μ.comp D.embed).ker M) (Matches ρ (entries M)) := by
  have := D.finite
  have hp := metered D h fee f hi main he r hd hk C hj hs budget hw hc e ρ hb M hpos hn
  refine ⟨hp.1.trans ?_,hp.2⟩
  have h₂ := budget.two
  have hdg := (Nat.le_succ s).trans (e.degree.trans (hw.trans budget.rows))
  have hdepth : C.depth + 1 ≤ A^3 :=
    Size.add h₂ ((C.depth_le D).trans (Nat.pow_le_pow_left hdg 2))
      (Nat.one_le_pow _ _ (by omega))
  have hsq : n^2 ≤ A^8 := by
    rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_left budget.rows _)) _
  have hcoef := (C.price hc).trans (Nat.pow_le_pow_left budget.rows 16)
  exact Size.mul hsq (Size.mul (Size.mul hdepth hcoef) (le_refl (A^34)))

end GI.LogSquared.Wide.VisibleTable
end
