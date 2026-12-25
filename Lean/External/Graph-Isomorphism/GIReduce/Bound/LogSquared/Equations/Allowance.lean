module

public import GIReduce.Bound.LogSquared.Equations.Displace

@[expose] public section

/-!
# Paying for the complete table at the original polynomial scale
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
def rowPower := 1561 + ShortClass.degreePower
def rowsBound (j : Internal d) (e : ℕ) := Cost.extent j e ^ rowPower
def tablePower (e : ℕ) := Child.sizePower e * rowPower * 14

theorem rows_fit (j : Internal d) (h : tablePower e ≤ w) :
    rowsBound j e ^ 14 ≤ Origin.size j w w := by
  rw [rowsBound,Cost.extent,Origin.size,← mul_pow,← pow_mul,← pow_mul,← Nat.mul_assoc (Child.sizePower e)]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (h.trans (Nat.le_add_right _ 2))

variable {p l s n : ℕ} [Fact p.Prime]
    {N : GI.Vector.Affine.Frame.{0,0} p (Fin s) d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (Z : Affine.Ready seed) (hs : N.Bounds n)
    (hn : n ≤ Cost.extent j e ^ 130)

set_option exponentiation.threshold 2048 in
include hs hn in
theorem room_for_rows : Room s Z.count (rowsBound j e) N.gens.length := by
  have hm := j.min_measure.trans (Cost.room j e)
  have h₂ : 2 ≤ Cost.extent j e := by omega
  have h₁ := Size.one (by omega : 1 ≤ Cost.extent j e)
  have hx : s ≤ n^6 := by simpa only [Fintype.card_fin] using hs.degree
  have hb := (Nat.pow_le_pow_left hn 6).trans_eq (Nat.pow_mul _ 130 6).symm
  have hg := hs.gens.trans ((Nat.pow_le_pow_left hn 12).trans_eq (Nat.pow_mul _ 130 12).symm)
  have hr := Z.bound.trans (Nat.mul_le_mul
    (hs.dimension.trans (Nat.pow_le_pow_left hn _))
    (Nat.pow_le_pow_left (Cost.extent_degree j e) ShortClass.degreePower))
  rw [← Nat.pow_mul,← Nat.pow_add] at hr
  exact ⟨Size.up h₂ (Size.one hm) (by unfold rowPower; omega),
    Size.up h₂ (Size.plus h₂ (hx.trans hb) h₁) (by unfold rowPower; omega),
    Size.up h₂ (Size.plus h₂ hr h₁) (by unfold rowPower; omega),
    Size.up h₂ hg (by unfold rowPower; omega)⟩


end GI.LogSquared.Wide.Equations
end
