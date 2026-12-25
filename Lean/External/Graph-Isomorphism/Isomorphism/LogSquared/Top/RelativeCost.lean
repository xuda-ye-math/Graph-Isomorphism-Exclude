module

public import Isomorphism.LogSquared.Top.RelativePrepare

@[expose] public section

/-!
# Bounding corrected entries on the input scale of the relative frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top.RelativeLeaf
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.LogSquared.Positions.Mixed.Chart

theorem transfer (a b : ℕ) (hm : m ≤ n^12) (hn : 16 ≤ n) :
    LogSquaredBudget a b (m + n^12) d ≤ LogSquaredBudget a (36*b) n d := by
  have h₂ := (by decide : 2 ≤ 16).trans hn
  have ht := Size.plus h₂ (Size.add h₂ hm (le_refl (n^12))) (Size.one h₂)
  have hr : m + n^12 + 2 ≤ (n+2)^36 :=
    (Size.up h₂ ht (by decide)).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  rw [LogSquaredBudget.scale,LogSquaredBudget.scale,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)

def entryA (v : ℕ) := 1024*v
def entryB (v t : ℕ) := 36*(Row.polynomialPower*v + (132+widthPower)*2 + ScalarRates.overhead t)

theorem corrected (v t : ℕ) (h : m ≤ n^12) (hn : 16 ≤ n) :
    correctedBudget d m (n^12) v t ≤ LogSquaredBudget (entryA v) (entryB v t) n d := by
  unfold correctedBudget entryA entryB
  exact transfer _ _ h hn

def fee (n d : ℕ) :=
  LogSquaredBudget (entryA scalarCoefficient) (entryB scalarCoefficient tracePower) n d

variable {L : Type} [Group L] {π : N.G →* L} {x : N.VectorPair}

theorem charged (hb : N.Bounds n) (Q : Prepared n π x) : Q.cost ≤ fee n d := by
  have hd := hb.dimension.trans
    (Nat.pow_le_pow_right (by have := hb.large; omega) (by decide : 6 ≤ 12))
  exact Q.bound.trans (corrected _ _ (Top.weight.trans hd) hb.large)

end GI.LogSquared.Wide.Top.RelativeLeaf
end
