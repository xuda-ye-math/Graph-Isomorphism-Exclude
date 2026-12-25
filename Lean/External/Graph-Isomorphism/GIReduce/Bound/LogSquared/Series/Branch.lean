module

public import GIReduce.Bound.LogSquared.Series.Reserve

@[expose] public section

/-!
# Charge one recursive call per target lift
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

open GI.Tables.Fixed.OrbitLayer
variable {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (L : Transversal B U)
    (a : Fin p.count) (M : Cells H n) (v : H)
    (next : Cells H L.reps.length → Dialogue F c w u (Answer H))

variable {A W b : ℕ} {r : Rates} {m : Meter} (budget : Reserve m r W fee A)
    (hl : L.reps.length ≤ W^4) (ih : ∀ grid, m.cost f (next grid) ≤ b)

include budget hl ih

theorem trial_bound (i : L.Index) :
    m.cost f (trial D h fee p L a M v next i) ≤ A^10 + b := by
  dsimp only [trial]
  rw [Meter.bind,Meter.bind,Meter.done,Nat.add_zero]
  exact Nat.add_le_add ((prepare_bound D h fee f p L a M _ m).trans
    (budget.prepare hl)) (ih _)

theorem abelian_bound :
    m.cost f (abelian D h fee p L a M v next) ≤ A^32 + L.reps.length*b := by
  apply le_trans (gather_bound D fee f _ m (trial_bound D h fee f p L a M v next budget hl ih))
  rw [Nat.mul_add,← Nat.add_assoc]
  exact Nat.add_le_add_right (budget.branch hl) _


end GI.LogSquared.Wide.Series
end
