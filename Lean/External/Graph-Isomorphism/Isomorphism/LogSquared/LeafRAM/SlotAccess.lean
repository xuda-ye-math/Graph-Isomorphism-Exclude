module

public import Isomorphism.LogSquared.LeafRAM.SlotDual
public import Isomorphism.LogSquared.LeafRAM.SlotConjugation

@[expose] public section

/-! # Recovering the presentation and the alphabet from a row number -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Module GI.Vector.Coordinates.Alternating GI.LogSquared.Alphabet
open scoped Root

open GI.LogSquared.QuotientChief

namespace Root

theorem slotInput {z : α → Root} (h : Word Γ (fun i => (z i).packet))
    (j : ∀ i, (z i).chief.activeSlots)
    (hj : Spectral.At Γ (fun i => (z i).chief.activeRows) j) :
    Word Γ (fun i => QuotientChief.input ((z i).slotCover (j i))) := by
  let t := layers (z := z) h
  let key := fun i => (z i).chief.activeRead.symm (j i)
  obtain ⟨r,s⟩ := t.activeCells j hj
  have ls := t.activeDenominator (fun i => (key i).1) r (fun i => (key i).2) s
  have gs := innerRead (z := z) h j hj
  apply Word.congr (t.data.degree.put.append (Word.append gs ls))
  intro i
  rw [QuotientChief.input,generator_word,relation_word]
  rfl

end Root

namespace AlternatingRow
variable (u : AlternatingRow)
open GI.RAM.First.Atom

variable {z : α → AlternatingRow}

instance : IsSimpleGroup u.sectionGroup.denote := (u.root.slotIso u.a).isSimpleGroup

instance : Group.IsPerfect u.sectionGroup.denote :=
  Group.IsPerfect.ofSurjective (f := (u.root.slotIso u.a).symm.toMonoidHom)
    (u.root.slotIso u.a).symm.surjective

def packet := header u.index.val u.root.packet

structure Access (Γ : Formula.Context α) (z : α → AlternatingRow) : Prop where
  word : Word Γ (fun i => (z i).root.packet)
  index : Num Γ (fun i => (z i).index.val)

theorem access (h : Word Γ (fun i => (z i).packet)) : Access Γ z := by
  obtain ⟨i,w⟩ := readNat h
  exact ⟨w,i⟩

namespace Access

variable (h : Access Γ z)
include h

theorem bind (n : α → ℕ) : Access (Γ.bindFin n) (fun v => z v.1) :=
  ⟨h.word.liftFin n,h.index.liftFin n⟩

theorem selected : Spectral.At Γ (fun i => (z i).root.chief.activeRows) (fun i => (z i).a) :=
  ⟨fun i => (z i).index,h.index,fun _ => rfl⟩

theorem degree : Num Γ (fun i => (z i).root.s) :=
  (Root.layers (z := fun i => (z i).root) h.word).data.degree

theorem elements : PermList Γ (fun i => (z i).generators.map ((z i).root.underlying (z i).a)) := by
  apply Word.congr (Root.innerRead (z := fun i => (z i).root) h.word (fun i => (z i).a) h.selected)
  intro i
  dsimp only
  rw [Root.innerList,List.map_map]
  rfl

theorem count : Num Γ (fun i => (z i).generators.length) :=
  Probe.count (l := fun i => (z i).generators)
    (f := fun i => (z i).root.underlying (z i).a) h.elements

theorem entries : Scan.Table (Γ.bindFin fun i => (z i).generators.length)
    (fun v => (z v.1).root.underlying (z v.1).a ((z v.1).generators.get v.2)) :=
  Probe.entries (l := fun i => (z i).generators)
    (f := fun i => (z i).root.underlying (z i).a) h.elements h.degree

theorem sectionWord : Word Γ (fun i => QuotientChief.input (z i).sectionGroup) :=
  Root.slotInput (z := fun i => (z i).root) h.word (fun i => (z i).a) h.selected

theorem natural (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).root.underlying (z i).a (g i))) :
    Num Γ (fun i => (z i).model.count) ∧ Scan.Table Γ (fun i => ((z i).label (g i)).val) := by
  have e := LetterRead.tableWord (fun i => (z i).sectionGroup)
    (fun i => (z i).root.renumber (z i).a (g i)) h.sectionWord hg (fun i => (z i).alternating)
  apply LetterRead.convert
  apply Word.congr e
  intro i
  rw [letter]

theorem size : Num Γ (fun i => (z i).model.count) := by
  refine (h.natural (fun _ => 1) ?_).1
  apply Word.congr (Scan.Table.identity h.degree)
  intro i
  dsimp only
  rw [map_one]

theorem labels : PermList Γ (fun i => (z i).dual.labels) := by
  let l := fun i => (z i).generators
  have step := (h.bind (fun i => (l i).length)).natural (fun v => (l v.1).get v.2) h.entries
  apply Word.congr (Probe.mapTables (l := l) (fun i g => ((z i).label g).val) h.count step.2)
  intro i
  dsimp only
  rw [AlternatingRow.labels]
  rfl

end Access
end AlternatingRow

end GI.LogSquared.Wide.Wire.LeafPlay
end
