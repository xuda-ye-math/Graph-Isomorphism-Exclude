module

public import Isomorphism.LogSquared.ProjectionRAM.Alternating
public import Isomorphism.LogSquared.ProjectionRAM.Choose
public import GIReduce.Bound.LogSquared.Chief.Build

@[expose] public section

/-! # One small conjugation action across the two order regimes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}

variable (main : GI.CFSG)

def action (u : Case) : u.w.Action orderPower :=
  if hs : u.small then Tags.small u.w u.seed main hs else u.action

theorem size (u : Case) (he : u.t.J.cyclicLifts = []) :
    (action main u).n ≤ u.t.J.logIndex * u.d ^ (ShortClass.degreePower+1) := by
  have hd := u.hd
  unfold action
  split
  · rename_i h
    exact (Tags.size u.w u.seed main h he).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  · rename_i h
    rw [u.large_action h]
    exact Nat.mul_le_mul (u.w.count_le u.seed.split he)
      ((u.w.letter_bound u.seed hd (u.seven h) (u.frame h).z.recognize).trans
        (Nat.le_self_pow (Nat.succ_ne_zero ShortClass.degreePower) u.d))

theorem limit (u : Case) (he : u.t.J.cyclicLifts = []) {j : ℕ} (h : SmallIndex j u.N u.t) :
    (action main u).n ≤ Listed.limit u.d u.N (j+ShortClass.degreePower) := by
  refine (size main u he).trans ?_
  rw [Listed.limit,Nat.add_assoc j,pow_add _ j]
  exact Nat.mul_le_mul (h.2.trans (Nat.pow_le_pow_left (Chief.log_domain _ _) _))
    (Nat.pow_le_pow_left ((Nat.le_add_right u.d 2).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _)

end Selected

end GI.LogSquared.ProjectionRAM
end
