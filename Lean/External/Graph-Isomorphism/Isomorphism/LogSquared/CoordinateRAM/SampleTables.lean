module

public import Isomorphism.LogSquared.CoordinateRAM.LetterFrame
public import GIReduce.LogSquared.Coordinates.FixedKernel
public import Isomorphism.SingleExponential.Chief.Complement

@[expose] public section

/-! # Read natural permutations directly on the displayed upper generators -/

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

include h ha nd
theorem upperTables :
    PermList Γ (fun i => ((C i).upperGenerators (a i)).map
      (fun g => (Physical.upperLetters (C i) (a i) (hl i) g).val)) := by
  let s := fun i => (C i).upperGenerators (a i)
  let F := sampleFrame a hl
  let k := fun i => (s i).length
  let g := fun z : Σ i, Fin (k i) => (s z.1).get z.2
  have hn := h.data.degree.congr (fun i => (h.view i).size.symm)
  have hs : PermList Γ (fun i => (s i).map (F i).act) :=
    Word.congr (h.upperWords a ha) (fun i => (h.view i).numberedSubgroup_list _ (s i))
  have hg := Atom.Probe.entries (l := s) (f := fun i => ⇑(F i).act) hs hn
  have ht := ((sampleReady h a ha nd hl).liftFin k).natural (g := g) hg
  exact Atom.Probe.mapTables (l := s) _ (Atom.Probe.count (l := s)
    (f := fun i => ⇑(F i).act) hs) ht

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
