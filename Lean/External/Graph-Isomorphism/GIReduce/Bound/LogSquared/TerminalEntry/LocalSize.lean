module

public import GIReduce.Bound.LogSquared.TerminalEntry.Dispatch

@[expose] public section

/-!
# A polynomial row bound uniform over the descending subframes
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal Equations GI.FiniteAlgebra
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
    {x : GI.Vector.Affine.Job M} {seed : x.Seed} {m : ℕ}

variable {n : ℕ}

def width (n : ℕ) := n^Equations.rowPower

theorem degree_width (hb : M.Bounds n) : Fintype.card P ≤ width n :=
  hb.degree.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hb.large)
    (by unfold Equations.rowPower; omega))

theorem displacement_room (Z : GI.LogSquared.Affine.Ready seed)
    (hb : M.Bounds n) (hd : d ≤ n) :
    Equations.Room (Fintype.card P) Z.count (width n) M.gens.length := by
  have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans hb.large
  have h₁ := Size.one (by omega : 1 ≤ n)
  have hr := Z.bound.trans (Nat.mul_le_mul hb.dimension
    (Nat.pow_le_pow_left hd GI.LogSquared.ShortClass.degreePower))
  rw [← Nat.pow_add] at hr
  unfold width
  exact ⟨Size.up h₂ (Size.one hb.large) (by unfold Equations.rowPower; omega),
    Size.up h₂ (Size.plus h₂ hb.degree h₁) (by unfold Equations.rowPower; omega),
    Size.up h₂ (Size.plus h₂ hr h₁) (by unfold Equations.rowPower; omega),
    Size.up h₂ hb.gens (by unfold Equations.rowPower; omega)⟩

def widthPower (e : ℕ) := Child.sizePower e * 10 * 39 * Equations.rowPower * 14

theorem width_fit (hl : widthPower e ≤ l) :
    width (VectorEntry.size j e) ^ 14 ≤ Origin.size j l l := by
  rw [width,VectorEntry.size,Cost.extent,← pow_mul _ _ 10,← pow_mul _ _ 39,
    ← pow_mul _ _ Equations.rowPower,← pow_mul _ _ 14,Origin.size,← mul_pow]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (hl.trans (Nat.le_add_right _ _))

end GI.LogSquared.Wide.TerminalEntry
end
