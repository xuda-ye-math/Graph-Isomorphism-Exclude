module

public import GIReduce.Bound.LogSquared.Series.Walk

@[expose] public section

/-!
# Polynomial loss for the whole series in each of the two budgets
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

variable {W A : ℕ} {m : Meter} {B : Subgroup H} (C : Chain H s B)
    (hs : C.narrow N) (budget : Reserve m r W fee A) (hw : N ≤ W)
    (hc : C.sizes.prod ≤ W^4)

include budget hw hc in
theorem price (hb : B ≤ ρ.toPerm.ker) (M : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ W^4) :
    Report f m s (A^61) (walk D h fee main he r hd C hs ρ hb M)
      (Compatible ρ (entries M)) (Matches ρ (entries M)) := by
  have := D.finite
  have hp := metered D h fee f main he r hd C hs budget hw hc ρ hb M hpos hn
  refine ⟨hp.1.trans ?_,hp.2⟩
  have h₂ := budget.two
  have hdg := (Nat.le_succ s).trans (h.fits.degree.trans (hw.trans budget.rows))
  have hdepth : C.depth + 1 ≤ A^3 :=
    Size.add h₂ ((C.depth_le D).trans (Nat.pow_le_pow_left hdg 2))
      (Nat.one_le_pow _ _ (by omega))
  have hsq : n^2 ≤ A^8 := by
    rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_left budget.rows _)) _
  have hcoef := (C.price hc).trans (Nat.pow_le_pow_left budget.rows 16)
  exact Size.mul hsq (Size.mul (Size.mul hdepth hcoef) (le_refl (A^34)))


end GI.LogSquared.Wide.Series
end
