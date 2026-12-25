module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPrimary
public import GIReduce.LogSquared.Positions.TreePassiveRoundScan
public import GIReduce.LogSquared.Positions.TreePassiveRoundEngine

@[expose] public section

/-!
# Data invariant under deletion, subgroup restriction and product changes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree
variable {p ℓ : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}

structure PanelState (p ℓ : ℕ) (P : Panel z) : Type 1 where
  prime : P.inPrime p
  axes : ∀ i, Small ℓ (P.T i)
  window : Window z ℓ
  radius : ℕ
  fits : z.r ≤ radius*z.t^8
  cutoff : ((∑ i, P.u i) * (z.r * (z.t+1))).sqrt + 1 ≤ z.M

abbrev panelEncoding (p ℓ : ℕ) [Fact p.Prime] : Encoding p :=
  fun v => PanelState p ℓ v.P

variable {P : Panel z} (H : PanelState p ℓ P)

def afterDelete (B : Finset P.I) : PanelState p ℓ (P.without B) where
  prime := keep_prime H.prime B
  axes i := H.axes i.val
  window := H.window
  radius := H.radius
  fits := H.fits
  cutoff := by
    refine le_trans ?_ H.cutoff
    apply Nat.add_le_add_right
    apply Nat.sqrt_le_sqrt
    apply Nat.mul_le_mul_right
    change ∑ i, rest B P.u i ≤ ∑ i, P.u i
    rw [rest_sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable [Fintype Y] [DecidableEq Y] (v : Instance p Y z)
    (S : PanelState p ℓ v.P)

def panelChildren (D : Setup v) : ChildCodes (panelEncoding p ℓ) v D :=
  fun j _ _ _ => afterDelete S j.1

omit [Fintype Y] [DecidableEq Y] in
include S in
theorem tuned_panel : v.Tuned := ⟨S.window.positive,S.cutoff⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

