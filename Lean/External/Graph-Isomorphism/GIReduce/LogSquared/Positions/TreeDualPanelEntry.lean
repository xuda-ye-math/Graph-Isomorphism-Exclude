module

public import GIReduce.LogSquared.Positions.TreeDualPanelActive

@[expose] public section

/-!
# Insert the active family into an actual frame input at its own cutoff
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] (b : ∀ i, Piece (T i) p r)
    (t : ℕ) (hc : Fintype.card I + 1 ≤ 2^(32*r))


open Function
variable {m : ℕ} [Fact p.Prime] {P Y α : Type} [Group P]
    (τ : P →* Equiv.Perm Y) (ht : Injective τ)
    (j : Cyclic (ZMod p) (nextGroup b P) m α)

def toFrame : nextGroup b P →* Full (fun i => (b i).tag.pair.position) Y :=
  (MonoidHom.snd _ _).prod (τ.comp (MonoidHom.fst _ _))

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)] [Fact p.Prime] in
include ht in
theorem frame_inj : Injective (toFrame b τ) := fun _ _ h =>
  Prod.ext (ht (congrArg Prod.snd h)) (congrArg Prod.fst h)

def frameEntry : Instance p Y (activeLimits b t) where
  P := activePanel b t hc
  d := m
  Output := α
  q := j.along (toFrame b τ) (frame_inj b τ ht)

local notation "V₀" => frameEntry b t hc τ ht j

theorem frame_tuned (hr : 0 < r) : (V₀).Tuned :=
  (V₀).tuned_of_cut (show 1 ≤ 32*r from Nat.mul_pos (by decide) hr) rfl

theorem frame_area :
    (V₀).area ≤ scale (32*r) t * (childNamed b j).squareCost := by
  change fullAmount b * (32*r*(t+1)) ≤ _
  rw [child_square]
  exact (Nat.mul_le_mul_right _ (full_amount_le b)).trans_eq (Nat.mul_right_comm _ _ _)

variable {O : Type} [Fintype O] (B : O → PassiveFactor p r)

theorem frame_weight :
    (V₀).weight (66 * ∑ o, passiveWidth (B o)) = m^2 * 2^(66 * currentWidth b B) := by
  change m^2 * 2^(66 * (∑ o, passiveWidth (B o)) +
    ∑ i, 2 * (33 * (b i).width)) = _
  simp only [currentWidth,Nat.mul_add,Finset.mul_sum,← Nat.mul_assoc]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

