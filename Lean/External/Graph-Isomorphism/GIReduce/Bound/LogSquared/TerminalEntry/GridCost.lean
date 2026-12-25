module

public import GIReduce.Bound.LogSquared.TerminalEntry.Recover
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Principal

@[expose] public section

/-!
# A polynomial bound for grid validation on the ambient input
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
variable {n : ℕ} (Y : M.Restriction) (hz : M.Bounds n)
include hz

theorem grid_cost (hd : d ≤ n) : Y.gridCharge n ≤ n^64 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have hw := Nat.pow_le_pow_left (le_refl n) 6
  have hm := hz.dimension
  have hr := Y.bound.trans hm
  have hg := hz.gens
  have htr := Size.mul hm (Size.mul hr (Size.plus h₂ h₁ (Size.mul (Size.one h₂) hg)))
  have hv := Size.mul (Size.one h₂) (Size.header h₂ hw (by decide : 1 ≤ 1) (Size.one hd))
  have ha := Y.area.trans ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm)
  have hl := Size.plus h₂
    ((Nat.pow_le_pow_left hz.degree 2).trans_eq (pow_mul _ 6 2).symm) h₁
  have hc := Size.mul ha (Size.plus h₂ (Size.plus h₂ hv
    (Y.bounds hz).gens) (Size.plus h₂ hl hl))
  have ht := Size.mul ((Nat.pow_le_pow_left hr 4).trans_eq (pow_mul _ 6 4).symm)
    ((Nat.pow_le_pow_left hl 3).trans_eq (pow_mul _ _ 3).symm)
  exact Size.plus h₂ (Size.plus h₂ htr hc) ht


def validation (Y : M.Restriction) (n : ℕ) :=
  Y.gridCharge n + Y.pairs.length * Descent.checks (Fintype.card P)

set_option exponentiation.threshold 512 in
theorem validation_bound (hd : d ≤ n) : validation Y n ≤ n^269 :=
  Size.plus ((by decide : 2 ≤ 16).trans hz.large) (grid_cost Y hz hd)
    (Size.mul (Y.area.trans (Principal.repetitions hz)) (Descent.checks_bound hz.large hz.degree))

end GI.LogSquared.Wide.TerminalEntry
end
