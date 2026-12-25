module

public import Isomorphism.SingleExponential.Chief.Render
public import Isomorphism.SingleExponential.Chief.Relative

@[expose] public section

/-!
# Connecting physical chief charts to ordinary table calls

The direct caller needs the class bound on the entire group. The
projected caller carries that bound on the visible quotient alone.
Both use the same installed chart and original faithful numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.RAM.Auxiliary.SingleExponential GI.Vector.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {aux : Solver} {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem Shown.direct_of_physical (w : Shown Γ z) (u : Physical aux)
    (hg : ∀ i, GammaHat (d i) (z i).M.G) :
    Word Γ (fun i => (((z i).installedGrid aux).packet ((z i).M.available (hg i))).encode) := by
  let := Frame.Chief.shortCells aux
  exact w.packet (renders_of_physical u) hg

theorem Shown.relative_of_physical (w : Shown Γ z) (u : Physical aux) :
    Word Γ (fun i => (((z i).installedGrid aux).packet
      (GI.Vector.Homogeneous.Relative.presentation (z i).M)).encode) := by
  let := Frame.Chief.shortCells aux
  exact w.coverPacket (renders_of_physical u)

theorem Shown.projected_of_physical (w : Shown Γ z) (u : Physical aux)
    (x : ∀ i, (z i).Projection) :
    letI := Frame.Chief.shortCells aux
    (∀ i, (x i).channel.sound) →
      GI.Quartic.TableRAM.Lifted.Ports Γ (fun i => (x i).channel) →
      Plays Γ (fun i => (x i).log) (fun i => (x i).answer) := by
  let := Frame.Chief.shortCells aux
  exact w.projected (renders_of_physical u) x

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
