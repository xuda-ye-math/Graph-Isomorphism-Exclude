module

public import Isomorphism.LogSquared.QuotientRAM.Output

@[expose] public section

/-! # Polynomial list of simple factors of one nonabelian chief section -/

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

namespace Piece
variable {c}

abbrev Request := Σ m : ℕ, Σ z : Cover (Fin m), Piece z

theorem measured :
    CoreRAM.Polynomial (fun q : Request => q.2.2.request)
      (fun q => q.2.2.answer q.2.2.blocks) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  exact visible (fun i => (e i).2.2) (given _ h)

/-- The input consists of a degree, ambient generators, lower generators
and upper generators. The output contains a separate list of permutations
for each simple factor. No auxiliary coordinate system is required. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (P : Piece c),
      ∃ l : List (List P.group), P.Complete l ∧
        RunsIn p P.request (P.answer l) ((P.request.length+2)^b) := by
  obtain ⟨p,b,run⟩ := measured
  exact ⟨p,b,fun m c P => ⟨_,P.complete,run ⟨m,c,P⟩⟩⟩

end Piece

end GI.LogSquared.QuotientChief
end
