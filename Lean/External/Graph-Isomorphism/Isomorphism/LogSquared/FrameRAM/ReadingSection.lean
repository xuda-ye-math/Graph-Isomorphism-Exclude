module

public import Isomorphism.LogSquared.FrameRAM.ReadingExact
public import Isomorphism.LogSquared.FrameRAM.TransversalRead

@[expose] public section

/-! # The scan returns the original lift on every selected transporter -/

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

theorem onTails (x : G) (hx : x ∈ tails N check ok s cap) :
    Scan.representative N check ok s cap (QuotientGroup.mk' N x) = x := by
  let _ := cosetEq N check ok
  unfold Scan.representative
  cases e : (tails N check ok s cap).find?
      (fun g => decide (QuotientGroup.mk' N g = QuotientGroup.mk' N x)) with
  | none => exact False.elim (List.find?_eq_none.mp e x hx (decide_eq_true rfl))
  | some y =>
    have hy := List.find?_some e
    exact List.inj_on_of_nodup_map (f := QuotientGroup.mk' N) (Scan.distinct N check ok s cap)
      (List.mem_of_find?_eq_some e) hx (of_decide_eq_true hy)

theorem selected_mem {X Y : Type} [DecidableEq Y] (f : X → Option Y) (xs : List X)
    {v : X} (hv : v ∈ selected f xs) : v ∈ xs := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨y,hy⟩ := defined f xs x hx
  exact List.mem_of_find?_eq_some ((skip f xs x y hy).trans (found f xs x hx))

theorem lifted {F I : Type} [Field F] [DecidableEq I]
    (D : Centers F (G ⧸ N) I) (i j : I) [DecidableEq (Iso D i j)] :
    (reps D i j (Scan.values N check ok s cap)).map (Scan.representative N check ok s cap) =
      selected (readArrow D i j ∘ QuotientGroup.mk' N) (tails N check ok s cap) := by
  rw [Scan.values, ← projection, List.map_map]
  exact List.map_congr_left (g := id) (fun x hx =>
    onTails N check ok s cap x (selected_mem _ _ hx)) |>.trans (List.map_id _)

end Readings

end GI.LogSquared.FrameRAM
end
