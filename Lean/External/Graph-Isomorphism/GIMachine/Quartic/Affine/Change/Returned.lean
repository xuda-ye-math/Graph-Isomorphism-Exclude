module

public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Affine.Change.Restricted
public import GIMachine.First.Quartic.LabelCells.Inputs

@[expose] public section

/-!
# Extracting all generator data of the returned subgroup

The successful quotient answer is an ordered list of generators and
one representative in the faithful action. Each generator is evaluated
on the parent data and the resulting matrix is read on the cut rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem parts (h : Data Γ u x) (b : ∀ a, GeneratorCoset (M a).G)
    (hw : Word Γ (fun a => (Payload.cosetCodec (m a)).put ((b a).project (u a)))) :
    Image.PermList Γ (fun a => (b a).generators.map (u a)) ∧
      Scan.Table Γ (fun a => u a (b a).rep) :=
  First.Quartic.LabelCells.readData (l := fun a => (b a).generators.map (u a))
    (w := fun a => (Codec.permutation (m a)).put (u a (b a).rep)) h.degree hw

theorem from_images (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows)) (l : ∀ a, List (M a).G)
    (hn : Num Γ (fun a => (l a).length))
    (ha : Word (Γ.bindFin fun a => (l a).length)
      (fun z => imageWord (M z.1) ((l z.1).get z.2))) :
    Word Γ (fun a => matrices ((C a).lower.restrict (l a))) := by
  let n := fun a => (l a).length
  have links := on_rows (h.liftFin n) (fun z => (l z.1).get z.2) (fun z => (C z.1).rows)
    ha (hc.liftFin n)
  have tensorData := collect Codec.nat.list.list l (fun a => block (C a)) hn links
  exact tensorData.congr fun a => (tensor (C a) (l a)).symm

theorem generated (E : Evaluates) (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows))
    (hu : ∀ a, Function.Injective (u a)) (l : ∀ a, List (M a).G)
    (hl : Image.PermList Γ (fun a => (l a).map (u a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((l a).map (x a).f)) ∧
      Word Γ (fun a => matrices ((C a).lower.restrict (l a))) := by
  let n := fun a => (l a).length
  let g := fun z : Σ a, Fin (n a) => (l z.1).get z.2
  have hn := Atom.Probe.count (l := l) (f := fun a => u a) hl
  have hg := Atom.Probe.entries (l := l) (f := fun a => u a) hl h.degree
  have lifted := h.liftFin n
  obtain ⟨ha,hf⟩ := E lifted (fun z => hu z.1) g hg
  refine ⟨?_,from_images h C hc l hn ha⟩
  exact Elimination.map_rows (p := p) (V := fun a => (M a).V)
    (cs := fun a => (M a).coords.tests) (l := l) (fun a => (x a).f) hn hf

end GI.RAM.First.Quartic.Inflation.Affine.Change
