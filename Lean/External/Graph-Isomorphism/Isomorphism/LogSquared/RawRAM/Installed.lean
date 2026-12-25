module

public import Isomorphism.LogSquared.RawRAM.Active

@[expose] public section

/-! # Affine traversal from four explicit leaf programs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

variable {extra : ι → Bits} {k : ℕ}

/-- Only the short scale and a word computed from the enclosing job are
    added to the visible input. The branch tests are internal. -/
structure Programs (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop where
  short : ∀ c : Call B, c.fits k → c.s = []
  stop : ∀ c : Call B, c.Stops k
  small : Small B extra k
  projected : Projected B extra k
  linear : Linear B extra k
  perfect : Perfect B extra k

theorem Programs.parts (h : Programs B extra k) : Parts B extra k :=
  ⟨h.short,h.stop,h.small,large h.projected (active_cases h.linear h.perfect)⟩

theorem installed {B : α → Pass.Policy} {extra : α → Bits} {d : α → ℕ}
    (scale : Num Γ (fun i => (Scales.mk (d i)).P)) (he : Word Γ extra)
    (eq : ∀ c : Call B, c.v.x.d = d c.i)
    (upper : ∀ i, (B i).upper = Wire.Exit.accepts (d i))
    (prog : Programs B extra k) : Pass.AffinePlayer Γ B :=
  player scale upper (parts scale he eq prog.parts)

end GI.LogSquared.Feedback.RawPlay
end
