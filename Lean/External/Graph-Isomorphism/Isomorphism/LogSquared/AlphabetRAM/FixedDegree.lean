module

public import Isomorphism.LogSquared.AlphabetRAM.Book

@[expose] public section

/-! # Testing an arbitrary fixed alternating degree from a permutation section -/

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


namespace Fixed
open GI.LogSquared.Alphabet.Elements

def matchesAlt (j : ℕ) : Prop := Nonempty (c.denote ≃* Alt j)

theorem count {j : ℕ} (h : matchesAlt c j) : Nat.card c.denote = Nat.card (Alt j) :=
  Nat.card_congr h.some.toEquiv

theorem criterion {j : ℕ} (hc : Nat.card c.denote = Nat.card (Alt j)) :
    Recognized (law (book c hc)) j ↔ matchesAlt c j :=
  recognize _

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

theorem test_fixed (x : Explicit.Wire.Given Γ u) (j : ℕ) :
    Num Γ (fun i => bit (matchesAlt (u i) j)) := by
  let r := Nat.card (Alt j)
  have s := Orders.order_word x
  have t := Binary.ofNum (Num.const Γ r)
  let P := fun i => Nat.card (u i).denote = r
  have check : Num Γ (fun i => bit (P i)) := by
    apply (bit_and (Binary.le s t) (Binary.le t s)).congr
    intro i
    exact congrArg bit (propext le_antisymm_iff.symm)
  apply cases_word check
  · have z : Explicit.Wire.Given (Γ.reindex (@Subtype.val α P)) (fun i => u i.1) :=
      ⟨x.degree.reindex _,x.gens.reindex _,x.relations.reindex _⟩
    apply output (products (r := r) (fun i => i.2) z)
    intro a b he
    have h : matchesAlt (u a.1) j ↔ matchesAlt (u b.1) j := by
      rw [← criterion (u a.1) a.2,← criterion (u b.1) b.2,he]
    exact congrArg (fun p => ones (bit p)) (propext h)
  apply (Num.const _ 0).ones.congr
  intro i
  exact congrArg ones (bit_false (fun h => i.2 (count (u i.1) h))).symm

/-- The program and its polynomial exponent can depend on the fixed
degree. We need only the two instances j = 7 and j = 8. -/
theorem test_program (j : ℕ) :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)),
      RunsIn p (QuotientChief.input c) (Codec.nat.put (bit (matchesAlt c j)))
        (((QuotientChief.input c).length+2)^b) := by
  have claim : CoreRAM.Polynomial (fun v : QuotientChief.Task => QuotientChief.input v.2)
      (fun v => Codec.nat.put (bit (matchesAlt v.2 j))) := by
    apply CoreRAM.polynomial
    intro α Γ e w
    exact (test_fixed (QuotientChief.read (z := fun i => (e i).2) w) j).put
  obtain ⟨p,b,h⟩ := claim
  exact ⟨p,b,fun m c => h ⟨m,c⟩⟩

end Fixed

end GI.LogSquared.Alphabet
end
