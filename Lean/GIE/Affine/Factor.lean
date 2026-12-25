module

public import GIE.Directions.Deck
public import GIE.Layers.Retract
public import Isomorphism.LogSquared.QuotientRAM.Interval
public import GIReduce.Bound.LogSquared.Chief.Source

@[expose] public section

/-! # A primitive elementary interval is a positive simple input to the leaf routine -/

noncomputable section
namespace GIE.Descent.Gap

set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.LogSquared GI.LogSquared.QuotientChief
open GI.Vector.Affine GI.Vector.Affine.Frame.Chief GI.LogSquared.Wide.Wire.LeafPlay
open GIE.Directions
open scoped Classical Elementary IsMulCommutative

variable {b : ℕ} {c : Cover (Fin b)} (a : Abelian c)

theorem elementary_simple : a.interval.action.Simple := by
  intro W hW
  apply (GI.Affine.irreducible a.interval.M a.interval.q a.chief.section_minimal).invariant W
  intro g v hv
  obtain ⟨y,rfl⟩ := c.project_surjective g
  have u : a.interval.action.left y v ∈ W := hW _ ⟨v,hv,rfl⟩
  rw [Elementary.action,GI.Faithful.Layer.conjugate_left] at u
  exact u

def firstFrame : Root where
  d := Fintype.card (Fin b)
  p := a.prime
  s := b
  P := Fin b
  N := a.interval.frame
  act := QuotientChief.act c
  view := ⟨(view c).e,(view c).points,(view c).action⟩
  simple := elementary_simple a
  positive := a.interval.positive

theorem degree_limit : (firstFrame a).d ≤ b := (Fintype.card_fin _).le

theorem dimension_limit : (firstFrame a).N.dimension ≤ (b+2)^2 := by
  have k := a.interval.frame.dimension_le_width.trans a.interval.width_le
  exact k.trans (Nat.pow_le_pow_left ((Fintype.card_fin _).le.trans (Nat.le_add_right _ _)) _)

def deck (main : GI.CFSG) : Deck where
  root := firstFrame a
  cap := (Scales.mk b).P ^ Positions.radius
  short := by
    let π := Elementary.proj (B := bottom c)
    let S := GI.LogSquared.Chief.origin π (QuotientGroup.mk'_surjective _) a.interval.M π a.interval.q
    obtain ⟨J,u,v⟩ := Positions.stabilizes (firstFrame a) main (degree_limit a)
      (dimension_limit a) S c.group.subtype Subtype.val_injective
    exact fits _ J u v

end GIE.Descent.Gap
