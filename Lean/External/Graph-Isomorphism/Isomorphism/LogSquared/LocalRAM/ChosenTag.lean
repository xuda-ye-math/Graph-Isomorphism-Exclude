module

public import Isomorphism.LogSquared.LocalRAM.Winner

@[expose] public section

/-! # The selected element in the faithful numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)

namespace Tag

variable {α : Type} {Γ : Context α} {v : α → Atom.View}
    {l : ∀ i, List (v i).G} {g : ∀ i, (v i).G}

variable (hn : Num Γ (fun i => (v i).n)) (hl : Shown Γ v l)

include hn hl

theorem selected (s : ∀ i, (v i).G) (hs : ∀ i, s i ≠ 1)
    (full : ∀ i t, t ∈ l i) :
    Scan.Table Γ (fun i => (v i).act (ShortClass.choose (l i) (s i) (l i))) := by
  let n := fun i => (l i).length
  have mask := test (Γ := Γ.bindFin n) (v := fun z => v z.1) (l := fun z => l z.1)
    (g := fun z => (l z.1).get z.2) (hn.liftFin n) (Word.liftFin hl n) (Atom.Probe.read v l hn hl)
  obtain ⟨k,hk,eq⟩ := find_some (l := l) (q := fun i => winner (l i))
    (g := fun i => ShortClass.choose (l i) (s i) (l i))
    (Atom.Probe.length v l hl) mask (fun i => chosen (l i) (s i) (hs i) (full i))
  apply Word.congr (Atom.Probe.get (f := fun i => (v i).act) (l := l) (i := k) hl hn hk)
  intro i
  exact congrArg (Codec.permutation _).put (congrArg (v i).act (eq i))

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
