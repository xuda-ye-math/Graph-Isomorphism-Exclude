module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Packet

@[expose] public section

/-!
# The two ordered calls of a rank test

Both tests read the same compressed packet. They differ in the
selected side and its representative, but translate the answers by
the same representative of the product. No answer is assumed correct
to compute either script.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (h : Rows.Measured Γ (fun i => (x i).row))
    (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include h

variable {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (ports : Ports Γ (fun i => (x i).port) T)
include hz ports

theorem first :
    Plays Γ (fun i => (x i).port.log ((x i).left (z i)))
      (fun i => QuarticJoined.reply (x i).target
        ((x i).port.output ((x i).left (z i)))) :=
  Half.trial (b := fun i => (x i).first) ⟨h,h.left heightOperations⟩
    (fun i => (z i).C) (fun i => (z i).left) (common (x := x) h z hz)
    ports (fun i => (z i).value.rep.1) (representatives (x := x) h z hz).1
    (fun i => (x i).target) (fun i => (z i).value.rep) (packetData (x := x) h z hz).2
    (fun i => (x i).π (z i)) (targetColumn (x := x) h z hz)

theorem second :
    Plays Γ (fun i => (x i).port.log ((x i).right (z i)))
      (fun i => QuarticJoined.reply (x i).target
        ((x i).port.output ((x i).right (z i)))) :=
  Half.trial (b := fun i => (x i).second) ⟨h,h.right heightOperations⟩
    (fun i => (z i).C) (fun i => (z i).right) (common (x := x) h z hz)
    ports (fun i => (z i).value.rep.2) (representatives (x := x) h z hz).2
    (fun i => (x i).target) (fun i => (z i).value.rep) (packetData (x := x) h z hz).2
    (fun i => (x i).π (z i)) (targetColumn (x := x) h z hz)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

