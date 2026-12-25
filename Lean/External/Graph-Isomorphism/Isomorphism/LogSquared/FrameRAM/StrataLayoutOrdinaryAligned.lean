module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryTranslate
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySectionPrice

@[expose] public section

/-! # After the two graded comparisons all remaining elements match the boundaries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary
open Blocks.Sections
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)

variable (c : GeneratorCoset s.G)

theorem into {A : Set s.G} (e : answers (some c) = A) (g : (s.tail c).G) : s.onto c g ∈ A := by
  rw [← e]
  exact (mul_mem_rightSet _ _ _).mpr (g : Tail.group c).property

theorem second (h : t.Stable u) (e : answers (some c) = t.topSet u) :
    ((t.below u h).after c).hit = s.onto c ⁻¹' t.both u := by
  rw [adjusted,t.low]
  ext g
  exact ⟨fun a => ⟨a,into c e g⟩,fun a => a.1⟩

def Fixed := ∀ g, g ∈ t.both u

theorem aligned (h : t.Stable u) (e : answers (some c) = t.both u) :
    (t.after c).Fixed u := by
  intro g
  have k := into c e g
  have m := h c.rep⁻¹
  constructor
  · change t.cover.move (t.x.U ⊓ u.U) (g : Tail.group c).val =
      t.cover.move t.y.U c.rep⁻¹ ⊓ u.U
    have a : t.cover.move (t.x.U ⊓ u.U) (g.val*c.rep) = t.y.U ⊓ u.U := k.1
    rw [← show t.cover.move (t.y.U ⊓ u.U) c.rep⁻¹ =
      t.cover.move t.y.U c.rep⁻¹ ⊓ u.U from by rw [t.cover.move_inf,m],
      ← a,← t.cover.move_mul,mul_inv_cancel_right]
  change t.cover.move (t.x.U ⊔ u.U) (g : Tail.group c).val =
    t.cover.move t.y.U c.rep⁻¹ ⊔ u.U
  have a : t.cover.move (t.x.U ⊔ u.U) (g.val*c.rep) = t.y.U ⊔ u.U := k.2
  rw [← show t.cover.move (t.y.U ⊔ u.U) c.rep⁻¹ =
    t.cover.move t.y.U c.rep⁻¹ ⊔ u.U from by rw [t.cover.move_sup,m],
    ← a,← t.cover.move_mul,mul_inv_cancel_right]

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
