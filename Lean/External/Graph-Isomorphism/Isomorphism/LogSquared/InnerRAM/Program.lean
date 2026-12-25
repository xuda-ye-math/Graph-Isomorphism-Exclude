module

public import Isomorphism.LogSquared.InnerRAM.Active

@[expose] public section

/-! # Polynomial inner-action recognition and lifting from generator images -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {m : ℕ} {c : Cover (Fin m)} [IsSimpleGroup c.denote]

def answer (F : Morphism c c) :=
  Codec.nat.put (bit (inner F)) ++ (Codec.permutation m).put (c.group.subtype (representative F))

structure Request where
  m : ℕ
  c : Cover (Fin m)
  [simple : IsSimpleGroup c.denote]
  f : Morphism c c

attribute [instance] Request.simple

theorem cost : CoreRAM.Polynomial (fun r : Request => r.f.input) (fun r => answer r.f) := by
  apply CoreRAM.polynomial
  intro α Γ e w
  let f := fun i => (e i).f
  have a := Morphism.parse f w
  exact (accepted f a).put.append (output f a)

/-- The section need not be given by a faithful action. The output element
implements the inner action when the leading flag is positive. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m))
      [IsSimpleGroup c.denote] (F : Morphism c c),
      (inner F ↔ ∃ x, Implements F x) ∧
      (inner F → Implements F (c.project (representative F))) ∧
      RunsIn p F.input (answer F) ((F.input.length+2)^b) := by
  obtain ⟨p,b,h⟩ := cost
  exact ⟨p,b,fun m c _ F => ⟨succeeds F,genuine F,h ⟨m,c,F⟩⟩⟩

end GI.LogSquared.InnerRAM
end
