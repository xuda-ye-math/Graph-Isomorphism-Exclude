module

public import Isomorphism.LogSquared.Top.Scale
public import GIReduce.LogSquared.Coordinates.PhysicalTable

@[expose] public section

/-!
# Bounding the genuine table on the permutation cover
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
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

variable (D : N.Chief) (covers : CoverFacts) (main : GI.CFSG)
    [Nontrivial N.V] (x : N.VectorPair)
    (L : MatchTable.Local (N := N) (joined D covers main) b)
    (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)

include hn hb in
omit [Nontrivial N.V] in
theorem measure (Z : Tables.Input N.G) (hr : Z.rows ≤ rowsBound j e ^ rowsPower)
    (hl : ∀ i j z, Z.cell i j = some z → z.generators.length ≤ Nat.card P * Nat.card P) :
    Z.measure (N.available hg) ≤ capacity j e ^ 14 := by
  obtain ⟨h₁,h₂,h₃⟩ := lower j e
  have he := (Nat.le_succ _).trans h₂
  have hp := hb.degree.trans (within hn (by decide))
  apply Size.packet _ (h₁.trans he) ((Nat.succ_le_succ hp).trans h₂)
    ((Nat.succ_le_succ hr).trans h₃)
  · simp only [Tables.Input.packet,List.length_map]
    exact (hb.gens.trans (within hn le_rfl)).trans he
  intro i j' a ha
  change (Z.cell i j').map (GeneratorCoset.project (N.available hg).action) = some a at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  change (z.generators.map (N.available hg).action).length ≤ _
  rw [List.length_map]
  have hs := hl i j' z hz
  rw [Nat.card_eq_fintype_card,← sq] at hs
  exact hs.trans ((Nat.pow_le_pow_left (hp.trans he) _).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (h₁.trans he)) (by decide)))


include hn hb in
theorem size :
    (Physical.table D covers main x L).measure (N.available hg) ≤
      capacity j e ^ 14 := by
  have hw := weight.trans (hb.dimension.trans (within hn (by decide)))
  have hr := (bounds D covers main).1.trans (Nat.pow_le_pow_left hw rowsPower)
  exact measure hg hb hn _ ((Physical.row_count D covers main).trans_le hr)
    (Physical.short D covers main x L)

end GI.LogSquared.Wide.Top
end
