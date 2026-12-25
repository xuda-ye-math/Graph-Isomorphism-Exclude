module

public import Isomorphism.LogSquared.QuotientRAM.Branch

@[expose] public section

/-! # Uniform dispatch from an input quotient and a position on its chief series -/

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

namespace Dispatch

def request (j : ℕ) := Codec.nat.put j ++ QuotientChief.input c

abbrev Query := Σ t : Task, Fin (length t.2)

theorem program :
    CoreRAM.Polynomial (fun q : Query => request q.1.2 q.2.val)
      (fun q => response q.1.2 q.2.val) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  unfold request at h
  obtain ⟨hj,w⟩ := readNat h
  exact supplied (read (z := fun i => (e i).1.2) w) (fun i => (e i).2) hj

/-- The endpoint lists and tag are computed, even when the input only
specifies a quotient and a level. There is no level for the trivial group. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (j : Fin (length c)),
      (∀ h, packet c j = (elementary c j h).packet) ∧
      (∀ h, packet c j = (product c j h).request) ∧
      RunsIn p (request c j) (response c j) (((request c j).length+2)^b) := by
  obtain ⟨p,b,run⟩ := program
  exact ⟨p,b,fun m c j => ⟨fun _ => rfl,fun _ => rfl,run ⟨⟨m,c⟩,j⟩⟩⟩

end Dispatch

end GI.LogSquared.QuotientChief
end
