module

public import Isomorphism.LogSquared.RawRAM.Branches

@[expose] public section

/-! # Assembling the size and probe tests before the residual service -/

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

structure Parts (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop where
  short : ∀ c : Call B, c.fits k → c.s = []
  stop : ∀ c : Call B, c.Stops k
  small : Small B extra k
  large : Large B extra k

variable {d : ι → ℕ}

theorem procedure (eq : ∀ c : Call B, c.v.x.d = d c.i) (run : Parts B extra k) :
    Procedure B (fun i => saved (Scales.mk (d i)).P (extra i)) := by
  intro β Δ c header hw
  have v := visible (c := c) (extra := extra) eq header hw
  apply Plays.ifTest (test c v.header hw k)
  · intro δ g hs
    exact (Plays.done (run.small _ (v.reindex g) hs)).congr
      (fun i => (run.short _ (hs i)).symm) (fun _ => rfl)
  · intro δ g hl
    exact screened run.large run.stop _ (v.reindex g) hl

theorem parts {B : α → Pass.Policy} {extra : α → Bits} {d : α → ℕ}
    (scale : Num Γ (fun i => (Scales.mk (d i)).P)) (he : Word Γ extra)
    (eq : ∀ c : Call B, c.v.x.d = d c.i) (run : Parts B extra k) : Leaves Γ B :=
  leaves (scale.put.append he) (procedure eq run)

end GI.LogSquared.Feedback.RawPlay
end
