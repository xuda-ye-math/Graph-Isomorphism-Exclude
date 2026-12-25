module

public import Isomorphism.LogSquared.QuotientRAM.Actions

@[expose] public section

/-! # The induced factor action and every generator image -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.Quartic.Large.Linear.Jobs.Transport
namespace Piece

abbrev ActionRequest := Σ m : ℕ, Σ z : Cover (Fin m), Piece z × z.group

theorem induced_cost :
    CoreRAM.Polynomial (fun q : ActionRequest => q.2.2.1.actionInput q.2.2.2)
      (fun q => q.2.2.1.actionOutput q.2.2.2) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let z := fun i => (e i).2.1
  let p := fun i => (e i).2.2.1
  let g := fun i => (e i).2.2.2
  obtain ⟨hg,r⟩ := Cursor.cut (x := fun i => (z i).group.subtype (g i))
    (fun i => Cursor.perm (e i).1) (tail := fun i => (p i).request) h
  exact action_word p (given p r) g hg

/-- The returned permutation sends a factor to its conjugate by the input
element. The parallel list of images is in the order of each original row. -/
theorem induced :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (P : Piece c) (g : c.group),
      P.Complete P.blocks ∧
      (∀ i : P.Index, listGroup (P.row (P.block i) g) =
        listGroup (P.block (P.movement.act i g))) ∧
      RunsIn p (P.actionInput g) (P.actionOutput g) (((P.actionInput g).length+2)^b) := by
  obtain ⟨p,b,run⟩ := induced_cost
  exact ⟨p,b,fun m c P g => ⟨P.complete,P.sends g,run ⟨m,c,P,g⟩⟩⟩

end Piece

end GI.LogSquared.QuotientChief
end
