module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixReadAt

@[expose] public section

/-! # Build the starting words and root tests from the same slot enumeration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

namespace Input
variable (h : Input Γ a)
include h

theorem rootsVisible :
    Archive.Visible Γ (fun i => (a i).image) (fun i => (a i).D.reps ([],[]) none) :=
  h.here.reps _ h.empty (fun _ => Nat.zero_le _) (fun _ => none) (Word.const Γ [])

theorem rootMatching : RootTests (fun i => (a i).D) (fun i => (a i).N) Γ := by
  let r := fun i => (a i).D.reps ([],[]) none
  let m := fun i => (r i).length
  let p := fun z : Σ i, Fin (m i) => (a z.1).tape.length
  let t := fun z : Σ y, Fin (p y) => (a z.1.1).tape.get z.2
  have h' := h.pull (extendBy Γ m)
  have h'' := h'.pull (extendBy _ p)
  exact bit_and (h''.same (x := fun z => (t z).1) h'.frameList.entries h''.empty)
    (h''.equalMove (v := fun z => (t z).2) (w := fun z => (r z.1.1).get z.1.2)
      h'.moveList.entries (Word.liftFin h.rootsVisible.entries p))

theorem ready :
    Ready (fun i => (a i).D) (fun i => (a i).N) Γ (fun i => (a i).U) := by
  let m := fun i => (a i).tape.length
  let t := fun z : Σ i, Fin (m i) => (a z.1).tape.get z.2
  have b := fun z : Σ i, Fin (m i) =>
    (a z.1).tape_mem (t z).1 (t z).2 (List.get_mem _ _)
  have j := h.pull (extendBy Γ m)
  refine ⟨h.depth,Archive.visible h.frameList.count ?_,?_,
    fun i => ((h.sound i).frames _).mpr (Nat.zero_le _),h.rootsVisible.count,h.rootMatching⟩
  · exact j.basic (fun z => (t z).1) h.frameList.entries (fun z => (b z).1)
      (fun _ => none) (Word.const _ []) (fun z => (t z).2)
      h.moveList.entries (fun z => (b z).2)
  · exact j.here.height (fun z => (t z).1) h.frameList.entries (fun z => (b z).1)

end Input

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
