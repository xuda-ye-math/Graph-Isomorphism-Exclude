module

public import GIReduce.Bound.Ordinary.Elementary.Screen
public import GIReduce.Bound.LogSquared.Equations.Choose

@[expose] public section

/-!
# A two-sided orbit test with the squared-logarithm cutoff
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

def cap (g : Internal d) (hd : 5 ≤ d) := LogSquaredBudget 1 1 (g.single hd).measure d

theorem cap_size : (g.single hd).measure ≤ cap g hd := by
  rw [cap,LogSquaredBudget.scale,pow_one,pow_one]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos)

def screen := q.task.leaf.job.screen (cap g hd) q.task.leaf.simple

def units := 1 + (q.task.leaf.job.probes (cap g hd) + ((screen q).rounds + (screen q).sections))

theorem units_bound : units q ≤ cap g hd ^ 28 := by
  have hm := cap_size (g := g) (hd := hd)
  have hs := q.task.leaf.size
  have ht := (by decide : 2 ≤ 16).trans (hs.large.trans hm)
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans ht)
  have h₂ := Size.one ht
  have h₃ := Size.one (le_refl (cap g hd))
  have hg := hs.gens.trans (Nat.pow_le_pow_left hm _)
  have hn := (screen q).length.trans (Nat.pow_le_pow_left
    (hs.degree.trans (Nat.pow_le_pow_left hm _)) 2)
  have hp := Nat.pow_le_pow_left (hs.degree.trans (Nat.pow_le_pow_left hm _)) 2
  rw [← Nat.pow_mul] at hn hp
  have hq := (screen q).bound.trans (Size.mul hn (Size.plus ht hp h₁))
  have hx := (q.task.leaf.job.probes_bound (cap g hd)).trans (Size.mul h₂ (Size.mul h₃
    (Size.mul (Size.add ht h₃ h₁) (Size.plus ht h₁ (Size.mul h₂ hg)))))
  exact Size.plus ht h₁ (Size.plus ht hx (Size.plus ht hn hq))


end GI.LogSquared.Wide.Equations
end
