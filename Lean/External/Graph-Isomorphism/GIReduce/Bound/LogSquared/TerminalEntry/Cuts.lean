module

public import GIReduce.Bound.LogSquared.TerminalEntry.Principal

@[expose] public section

/-!
# Charging cut selection by the supplied dimension and characteristic
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
variable {n : ℕ} (hb : M.Bounds n)
include hb
omit [DecidableEq P]

theorem cut_cost (hd : d ≤ n) : M.cutCharge ≤ n^40 := by
  have h₂ := (by decide : 2 ≤ 16).trans hb.large
  have hp := hb.characteristic.trans hd
  have hsq := Nat.pow_le_pow_left hb.width 2
  rw [← pow_mul] at hsq
  have hm := M.algebraSize.trans hsq
  have hn := M.commutantSize.trans hsq
  have ht : (M.action.opTests M.coords).length ≤ n^12 := by
    rw [M.action.opTests_length]
    exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
      ((sq M.width).symm.le.trans hsq)
  have hr := Size.mul (Size.mul hn hn) hn
  rw [GI.Vector.Affine.Frame.cutCharge,M.action.opMoves_length]
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.mul (Size.add h₂ hb.gens hb.gens) ht) (Size.mul hm hm)) (Size.mul hm hn))
    (Size.add h₂ hr hr)) (Size.mul (Size.one hp) (Size.mul hn hn)))
    (Size.one ((by decide : 8 ≤ 16).trans hb.large))

set_option exponentiation.threshold 512 in
theorem node_cost (hd : d ≤ n) : Descent.node M n ≤ n^257 := by
  have h₂ := (by decide : 2 ≤ 16).trans hb.large
  have h₁ := Size.one ((by decide : 4 ≤ 16).trans hb.large)
  have h₅ := Size.one ((by decide : 5 ≤ 16).trans hb.large)
  exact Size.plus h₂ (Size.plus h₂ (cut_cost hb hd)
    (Size.plus h₂ (Size.mul h₁ (le_refl (n^12))) h₅)) (Descent.checks_bound hb.large hb.degree)

end GI.LogSquared.Wide.TerminalEntry
end
