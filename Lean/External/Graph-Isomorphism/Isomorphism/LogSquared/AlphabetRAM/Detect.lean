module

public import Isomorphism.LogSquared.AlphabetRAM.Visible

@[expose] public section

/-! # Reading the test for a natural-letter action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


structure SimpleSection where
  m : ℕ
  c : Cover (Fin m)
  simple : IsSimpleGroup c.denote
  perfect : Group.IsPerfect c.denote

theorem test :
    CoreRAM.Polynomial (fun x : SimpleSection => QuotientChief.input x.c)
      (fun x => Codec.nat.put (bit (large x.c.denote))) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let : ∀ i, IsSimpleGroup (e i).c.denote := fun i => (e i).simple
  let : ∀ i, Group.IsPerfect (e i).c.denote := fun i => (e i).perfect
  exact (detect (QuotientChief.read (z := fun i => (e i).c) h)).put

/-- A single bit program selects the natural domain from each simple
presentation, ignoring any bound on its composition factors. -/
theorem detect_uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m))
      [IsSimpleGroup c.denote] [Group.IsPerfect c.denote],
      RunsIn p (QuotientChief.input c) (Codec.nat.put (bit (large c.denote)))
        (((QuotientChief.input c).length+2)^b) := by
  obtain ⟨p,b,go⟩ := test
  exact ⟨p,b,fun m c s t => go ⟨m,c,s,t⟩⟩

end GI.LogSquared.Alphabet
end
