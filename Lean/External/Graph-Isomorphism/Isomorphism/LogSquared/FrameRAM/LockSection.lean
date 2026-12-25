module

public import Isomorphism.LogSquared.FrameRAM.ReadingSection
public import Isomorphism.LogSquared.FrameRAM.LockRead

@[expose] public section

/-! # Lift all identity arrows in the order of the quotient list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Readings
open Blocks Blocks.Sections
variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] (check : G → Bool)
    (ok : ∀ g, check g = true ↔ g ∈ N) (s : List G) (cap : ℕ)

theorem stabilizing {Y : Type} [DecidableEq Y] (f : G ⧸ N → Option Y) :
    ((Scan.values N check ok s cap).filter (fun g => decide (f g = f 1))).map
        (Scan.representative N check ok s cap) =
      (tails N check ok s cap).filter
        (fun x => decide (f (QuotientGroup.mk' N x) = f (QuotientGroup.mk' N 1))) := by
  rw [map_one, Scan.values, List.filter_map, List.map_map]
  exact (List.map_congr_left (g := id) (fun x hx =>
    onTails N check ok s cap x (List.mem_filter.mp hx).1)).trans (List.map_id _)

end Readings

end GI.LogSquared.FrameRAM
end
