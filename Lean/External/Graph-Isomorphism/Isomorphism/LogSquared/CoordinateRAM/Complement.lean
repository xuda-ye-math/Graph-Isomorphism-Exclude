module

public import Isomorphism.LogSquared.CoordinateRAM.SampleTables

@[expose] public section

/-! # Generate the pointwise stabilizer and test its computed projector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)
variable (nd : Num Γ d) (hl : ∀ i, compress (C i) (a i))

open GI.FiniteAlgebra GI.Vector.Affine Module
variable (B : ∀ i, Finset (Fin (Physical.count (C i) (a i) (hl i)))) (hB : Layers.VisibleSubset Γ B)

include h ha nd hB
theorem fixedWords : PermList Γ (fun i =>
    (Physical.fixedUpper (C i) (a i) (hl i) (B i)).map
      ((u i).comp ((C i).upperSection (a i)).subtype)) := by
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  let s := fun i => (C i).upperGenerators (a i)
  have hn : Num Γ (fun i => (V i).n) :=
    h.data.degree.congr fun i => (h.view i).size.symm
  have hs : PermList Γ (fun i => (s i).map (V i).act) :=
    Word.congr (h.upperWords a ha) fun i => (h.view i).numberedSubgroup_list _ (s i)
  have hw := Atom.Pointwise.fixed_words V s
    (fun i => Physical.upperLetters (C i) (a i) (hl i)) B hn
    (letterCount h a ha nd hl) hB hs (upperTables h a ha nd hl)
  exact Word.congr hw fun i =>
    ((h.view i).numberedSubgroup_list _ (Physical.fixedUpper (C i) (a i) (hl i) (B i))).symm

variable [∀ i, Nontrivial (M i).V]

theorem fixedMatrices : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    (Physical.matrices (C i) (a i) (hl i) (B i))) := by
  let s := fun i => Physical.fixedUpper (C i) (a i) (hl i) (B i)
  let f := fun i => ⇑((u i).comp ((C i).upperSection (a i)).subtype)
  let k := fun i => (s i).length
  have hs := fixedWords h a ha nd hl B hB
  have hn := Atom.Probe.count (l := s) (f := f) hs
  have hg := Atom.Probe.entries (l := s) (f := f) hs h.data.degree
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have ht := (h.liftFin k).activeLift (fun z => a z.1) (ha.liftFin k)
    (fun z => (C z.1).upperFix (a z.1) (g z)) hg
  exact Elimination.map_rows (l := s) (cs := fun i => (M i).coords.endomorphisms.tests)
    (fun i v => ((C i).activeLift (a i) ((C i).upperFix (a i) v)).restrictScalars (ZMod (p i))) hn ht

theorem fixedKernel : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    (Physical.kernelRows (C i) (a i) (hl i) (B i))) := by
  let l := fun i => Physical.matrices (C i) (a i) (hl i) (B i)
  have hb := h.data.endAdjoin l (fixedMatrices h a ha nd hl B hB)
  exact h.data.productEqualizer _ hb (fun i => (C i).activeAlgebra (a i))
    (h.activeAlgebra a ha)

theorem fixedTest : Num Γ (fun i => bit
    (Partial.projector (M i).coords.endomorphisms
      (Physical.kernelRows (C i) (a i) (hl i) (B i)) ≠ 0)) := by
  let k := fun i => Physical.kernelRows (C i) (a i) (hl i) (B i)
  have hp := h.data.projector k (fixedKernel h a ha nd hl B hB)
  have hz := Elimination.zero_row (fun i => (M i).coords.endomorphisms.tests) h.data.endWidth
  exact bit_not (GI.RAM.Quartic.Inspect.equal (fun i => (M i).coords.endomorphisms)
    (fun i => Partial.projector (M i).coords.endomorphisms (k i)) (fun _ => 0) hp hz)


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
