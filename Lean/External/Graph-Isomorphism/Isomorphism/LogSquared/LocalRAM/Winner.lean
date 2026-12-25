module

public import Isomorphism.LogSquared.LocalRAM.FirstMinimum

@[expose] public section

/-!
# Comparing a candidate against every nonidentity element
-/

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

theorem test (hg : Scan.Table Γ (fun i => (v i).act (g i))) :
    Num Γ (fun i => bit (winner (l i) (g i) = true)) := by
  let n := fun i => (l i).length
  let p := fun (i : α) (k : Fin (n i)) => (l i).get k ≠ 1 ∧
    ShortClass.length (l i) ((l i).get k) < ShortClass.length (l i) (g i)
  have unit := QuarticProjection.identity (g := g) (fun i => (v i).act) (fun i => (v i).faithful) hn hg
  have gs := Atom.Probe.read v l hn hl
  have one := QuarticProjection.identity (Γ := Γ.bindFin n) (g := fun i => (l i.1).get i.2) (fun i => (v i.1).act)
    (fun i => (v i.1).faithful) (hn.liftFin n) gs
  have hot := classSize (v := v) (l := l) (g := g) hn hl hg
  have sizes := classSize (Γ := Γ.bindFin n) (g := fun i => (l i.1).get i.2)
    (v := fun i => v i.1) (l := fun i => l i.1)
    (hn.liftFin n) (Word.liftFin hl n) gs
  have lt := sizes.iteLt (hot.liftFin n) (Num.const _ 1) (Num.const _ 0)
  have mask : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2)) := by
    refine bit_and (bit_not one) ?_
    apply lt.congr
    intro z
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply (bit_and (bit_not unit) (noneFin (p := p) (Atom.Probe.length v l hl) mask)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [winner_iff,List.forall_mem_iff_get]
  simp only [p,not_and,not_lt]
  rfl

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
