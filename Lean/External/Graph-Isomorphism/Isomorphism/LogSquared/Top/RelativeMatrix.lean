module

public import Isomorphism.LogSquared.Top.RelativeSlots
public import GIReduce.LogSquared.Coordinates.PhysicalTable
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Cells

@[expose] public section

/-!
# Bounding the refined table using only the ambient presentation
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

def room (n : ℕ) := (n^12) ^ (rowsPower + 1)

theorem floor (hn : 16 ≤ n) :
    16 ≤ n^12 ∧ n^12 + 1 ≤ room n ∧ (n^12)^rowsPower + 1 ≤ room n := by
  have hm := hn.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  have h₂ := (by decide : 2 ≤ 16).trans hm
  have h₁ := (by decide : 1 ≤ 16).trans hm
  have hr := Size.add h₂ (le_refl ((n^12) ^ rowsPower)) (Nat.one_le_pow _ _ h₁)
  exact ⟨hm,(Nat.succ_le_succ (Nat.le_self_pow
    (show rowsPower ≠ 0 by unfold rowsPower; omega) _)).trans hr,hr⟩

variable (D : N.Chief) (covers : CoverFacts) (main : GI.CFSG)
    [Nontrivial N.V] (x : N.VectorPair)
    (L : MatchTable.Local (N := N) (joined D covers main) b)
    (hb : N.Bounds n)

include hb in
omit [Nontrivial N.V] in
theorem measure (Z : Tables.Input N.G) (hr : Z.rows ≤ (n^12) ^ rowsPower)
    (hl : ∀ i j z, Z.cell i j = some z → z.generators.length ≤ Nat.card P * Nat.card P) :
    Z.measure (Relative.presentation N) ≤ room n ^ 14 := by
  obtain ⟨h₁,h₂,h₃⟩ := floor hb.large
  have he := (Nat.le_succ _).trans h₂
  have hp := hb.degree.trans (Nat.pow_le_pow_right (by have := hb.large; omega) (by decide : 6 ≤ 12))
  apply Size.packet _ (h₁.trans he) ((Nat.succ_le_succ hp).trans h₂)
    ((Nat.succ_le_succ hr).trans h₃)
  · simp only [Tables.Input.packet,List.length_map]
    exact hb.gens.trans he
  intro i j' a ha
  change (Z.cell i j').map (GeneratorCoset.project (Relative.presentation N).action) = some a at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  change (z.generators.map (Relative.presentation N).action).length ≤ _
  rw [List.length_map]
  have hs := hl i j' z hz
  rw [Nat.card_eq_fintype_card,← sq] at hs
  exact hs.trans ((Nat.pow_le_pow_left (hp.trans he) _).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (h₁.trans he)) (by decide)))


include hb in
theorem size :
    (Physical.table D covers main x L).measure (Relative.presentation N) ≤
      room n ^ 14 := by
  have hw := weight.trans (hb.dimension.trans (Nat.pow_le_pow_right (by have := hb.large; omega) (by decide : 6 ≤ 12)))
  have hr := (bounds D covers main).1.trans (Nat.pow_le_pow_left hw rowsPower)
  exact measure hb _ ((Physical.row_count D covers main).trans_le hr)
    (Physical.short D covers main x L)

end GI.LogSquared.Wide.Top.RelativeLeaf
end
