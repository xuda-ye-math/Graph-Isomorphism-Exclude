module

public import GIReduce.LogSquared.Positions.TreeDualPanelPrice

@[expose] public section

/-!
# Install paired active positions with inherited period and cost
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

def fullAmount := ∑ i, Nat.clog 2 (Nat.card (b i).tag.pair.position)
def activeLimits := limitsAt (32*r) t (65*(32*r)^2) (fullAmount b)

def activePanel : Panel (activeLimits b t) where
  I := I
  T i := (b i).tag.pair.position
  points i := (b i).tag.pair.table
  L := pairedActions (fun i => (b i).tag.pair)
  fields i := inferInstanceAs (Finite (b i).tag.pair.model.field)
  vectors i := inferInstanceAs (Fintype (b i).tag.pair.space)
  vecEq i := inferInstanceAs (DecidableEq (b i).tag.pair.space)
  forms i := Fintype.ofEquiv _ (b i).tag.pair.dual
  formEq i := (b i).tag.pair.dual.symm.injective.decidableEq
  u i := Nat.clog 2 (Nat.card (b i).tag.pair.position)
  w i := 33*(b i).width
  size i := Nat.le_pow_clog (by decide) _
  periods i := (b i).tag.cost.period
  cap i := (b i).order_bound
  width i := (b i).tag.pair.width.le.trans (b i).active_bound
  count := hc

omit [DecidableEq I] [∀ i, DecidableEq (T i)] in
theorem full_amount_le : fullAmount b ≤ 65 * ∑ i, (b i).weight := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (b i).tag.cost.order

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

