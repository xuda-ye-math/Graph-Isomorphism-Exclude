module

public import Isomorphism.LogSquared.AlphabetRAM.Select

@[expose] public section

/-! # All natural-letter isomorphisms with one absolute polynomial exponent -/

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


open GI.Simple Fixed
namespace Seven

structure Job where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  a : Arrow c d
  s : NaturalAlternating c.denote
  simple : IsSimpleGroup c.denote
  perfect : Group.IsPerfect c.denote

theorem minimum [IsSimpleGroup c.denote] (s : NaturalAlternating c.denote) :
    (chosen c s).count = minIndex c.denote := by
  refine Nat.le_antisymm (bounded c s (embeds_minIndex _)).2 ?_
  let e := (chosen c s).ident
  exact minIndex_le_of_embedsSym
    (show EmbedsSym (chosen c s).count c.denote from
      ⟨(alternatingGroup (Fin (chosen c s).count)).subtype.comp e.toMonoidHom,
        Subtype.val_injective.comp e.injective⟩)

theorem measured :
    CoreRAM.Polynomial (fun x : Job => x.a.F.input)
      (fun x => table (transport x.a x.s)) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let : ∀ i, IsSimpleGroup (e i).c.denote := fun i => (e i).simple
  let : ∀ i, Group.IsPerfect (e i).c.denote := fun i => (e i).perfect
  exact fullTable (fun i => (e i).a) h (fun i => (e i).s)

/-- The fixed-degree tables occur only at seven and eight. For all larger
degrees the same polynomial construction recovers the natural alphabet.
Neither a letter bijection nor an identifying isomorphism is part of the
input. Lifts of the generator images specify which isomorphism to realize. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      [IsSimpleGroup c.denote] [Group.IsPerfect c.denote]
      (a : Arrow c d) (s : NaturalAlternating c.denote),
      (chosen c s).count = minIndex c.denote ∧
      (transport a s).altCongrHom =
        ((chosen c s).ident.symm.trans a.iso).trans (chosen d (target a s)).ident ∧
      RunsIn p a.F.input (table (transport a s)) ((a.F.input.length+2)^b) := by
  obtain ⟨p,b,go⟩ := measured
  exact ⟨p,b,fun m k c d v w a s =>
    ⟨minimum c s,NaturalModel.induced_eq _ _ _,go ⟨m,k,c,d,a,s,v,w⟩⟩⟩

end Seven

/-- Every section not using natural letters is covered by the element
branch, including the simple groups with exceptional outer automorphisms. -/
theorem remaining {T : Type} [Group T] (h : ¬ NaturalAlternating T) : ¬ large T := by
  rintro ⟨j,hj,e⟩
  exact h ⟨j,by omega,e⟩

end GI.LogSquared.Alphabet
end
