module

public import Isomorphism.SingleExponential.Chief.Letters
public import GIMachine.Table.SingleExponential.Stabilizer
public import GIMachine.Quartic.Affine.Inspect.Adjoin
public import Isomorphism.Enumeration.Chief.Active.Complement

@[expose] public section

/-!
# Reading a complementary action by generators

The faithful domain and the natural letters form the two columns
of the stabilizer computation. The operator saturation uses lifted
generators only. Its output gives exactly the old ordered equalizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.FiniteAlgebra Module

variable (nd : Num Γ d) (main : ∀ _ : α, GI.CFSG.Factors)
    (hl : ∀ i, (C i).needsLetters (a i))
    (B : ∀ i, Finset ((C i).lettersOf (a i) (main i) (hl i)))
    (hB : VisibleSubset Γ B)

include h ha nd

theorem upperTables :
    PermList Γ (fun i => ((C i).upperGenerators (a i)).map
      (fun g => ((C i).upperLetters (main i) (a i) (hl i) g).val)) := by
  let s := fun i => (C i).upperGenerators (a i)
  let f := fun i => ⇑((u i).comp ((C i).upperSection (a i)).subtype)
  let k := fun i => (s i).length
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have hs := h.upperWords a ha
  have hg := Atom.Probe.entries (l := s) (f := f) hs h.data.degree
  have ht := (h.liftFin k).factorPerm (fun z => a z.1) (ha.liftFin k) (nd.liftFin k)
    (fun z => main z.1) (fun z => hl z.1) (fun z => (C z.1).upperFix (a z.1) (g z)) hg
  apply Atom.Probe.mapTables (l := s) _ (Atom.Probe.count (l := s) (f := f) hs)
  apply Word.congr ht
  intro z
  exact congrArg (Codec.permutation _).put
    ((C z.1).letterPerm_inner (a z.1) (main z.1) (hl z.1) (g z))

include hB

theorem fixedWords : PermList Γ (fun i =>
    ((C i).fixedUpper (main i) (a i) (hl i) (B i)).map
      ((u i).comp ((C i).upperSection (a i)).subtype)) := by
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  let s := fun i => (C i).upperGenerators (a i)
  have hn : Num Γ (fun i => (V i).n) :=
    h.data.degree.congr fun i => (h.view i).size.symm
  have hs : PermList Γ (fun i => (s i).map (V i).act) :=
    Word.congr (h.upperWords a ha) fun i => (h.view i).numberedSubgroup_list _ (s i)
  have hw := Atom.Pointwise.fixed_words V s
    (fun i => (C i).upperLetters (main i) (a i) (hl i)) B hn
    (h.factorLetters a ha nd main hl) hB hs (h.upperTables a ha nd main hl)
  exact Word.congr hw fun i =>
    ((h.view i).numberedSubgroup_list _ ((C i).fixedUpper (main i) (a i) (hl i) (B i))).symm

variable [∀ i, Nontrivial (M i).V]

theorem fixedMatrices : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    ((C i).fixedMatrices (main i) (a i) (hl i) (B i))) := by
  let s := fun i => (C i).fixedUpper (main i) (a i) (hl i) (B i)
  let f := fun i => ⇑((u i).comp ((C i).upperSection (a i)).subtype)
  let k := fun i => (s i).length
  have hs := h.fixedWords a ha nd main hl B hB
  have hn := Atom.Probe.count (l := s) (f := f) hs
  have hg := Atom.Probe.entries (l := s) (f := f) hs h.data.degree
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have ht := (h.liftFin k).activeLift (fun z => a z.1) (ha.liftFin k)
    (fun z => (C z.1).upperFix (a z.1) (g z)) hg
  exact Elimination.map_rows (l := s) (cs := fun i => (M i).coords.endomorphisms.tests)
    (fun i v => ((C i).activeLift (a i) ((C i).upperFix (a i) v)).restrictScalars (ZMod (p i))) hn ht

theorem fixedKernel : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    ((C i).complementKernel (main i) (a i) (hl i) (B i))) := by
  let l := fun i => (C i).fixedMatrices (main i) (a i) (hl i) (B i)
  have hb := h.data.endAdjoin l (h.fixedMatrices a ha nd main hl B hB)
  apply (h.data.productEqualizer _ hb (fun i => (C i).activeAlgebra (a i))
    (h.activeAlgebra a ha)).congr
  intro i
  exact congrArg (Elimination.rows (M i).coords.endomorphisms.tests)
    ((C i).fixed_equalizer (main i) (a i) (hl i) (B i))

theorem fixedTest : Num Γ (fun i => bit
    (Partial.projector (M i).coords.endomorphisms
      ((C i).complementKernel (main i) (a i) (hl i) (B i)) ≠ 0)) := by
  let k := fun i => (C i).complementKernel (main i) (a i) (hl i) (B i)
  have hp := h.data.projector k (h.fixedKernel a ha nd main hl B hB)
  have hz := Elimination.zero_row (fun i => (M i).coords.endomorphisms.tests) h.data.endWidth
  exact bit_not (GI.RAM.Quartic.Inspect.equal (fun i => (M i).coords.endomorphisms)
    (fun i => Partial.projector (M i).coords.endomorphisms (k i)) (fun _ => 0) hp hz)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
