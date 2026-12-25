module

public import GIReduce.Bound.LogSquared.VisibleTable.Abelian

@[expose] public section

/-!
# Paying once for each lift with the relative presentation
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
open Series
variable (hi : μ.ker ≤ D.embed.range)
open GI.Tables.Fixed.OrbitLayer
variable {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (Y : Transversal B U)
    (a : Fin p.count) (M : Cells H n) (v : H)
    (next : Cells H Y.reps.length → Dialogue F c w u (Answer H))

variable {A W b : ℕ} {r : Rates} {bM : Meter} (budget : Reserve bM r W fee A)
    (hl : Y.reps.length ≤ W^4) (ih : ∀ grid, bM.cost f (next grid) ≤ b)

include budget hl ih

theorem trial_bound (i : Y.Index) :
    bM.cost f (trial D h fee hi p Y a M v next i) ≤ A^10 + b := by
  dsimp only [trial]
  rw [Meter.bind,Meter.bind,Meter.done,Nat.add_zero]
  exact Nat.add_le_add ((prepare_bound D h fee f hi p Y a M _ bM).trans
    (budget.prepare hl)) (ih _)

theorem abelian_bound :
    bM.cost f (abelian D h fee hi p Y a M v next) ≤ A^32 + Y.reps.length*b := by
  apply le_trans (gather_bound D fee f _ bM (trial_bound D h fee f hi p Y a M v next budget hl ih))
  rw [Nat.mul_add,← Nat.add_assoc]
  exact Nat.add_le_add_right (budget.branch hl) _

end GI.LogSquared.Wide.VisibleTable
end
