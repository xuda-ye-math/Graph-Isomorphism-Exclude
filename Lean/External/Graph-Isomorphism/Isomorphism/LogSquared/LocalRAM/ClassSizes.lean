module

public import Isomorphism.LogSquared.LocalRAM.Panels
public import Isomorphism.First.Quartic.Projection.Enumerate

@[expose] public section

/-!
# Reading class sizes on a regular alphabet

The element list is explicit on this branch. For each candidate
form the conjugates in list order and remove duplicates in the
faithful permutation representation.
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

theorem classSize (hn : Num Γ (fun i => (v i).n)) (hl : Shown Γ v l)
    (hg : Scan.Table Γ (fun i => (v i).act (g i))) :
    Num Γ (fun i => ShortClass.length (l i) (g i)) := by
  let n := fun i => (l i).length
  let a := fun i x => (v i).act (x * g i * x⁻¹)
  have h := Atom.Probe.read v l hn hl
  have hm := hn.liftFin n
  have u : PermList Γ (fun i => (l i).map (a i)) := by
    apply Atom.Probe.mapTables (l := l) a (Atom.Probe.length v l hl)
    apply Word.congr ((h.mul (hg.liftFin n) hm).mul (h.inv hm) hm)
    intro i
    simp only [a,map_mul,map_inv]
  apply (QuarticProjection.dedup hn u).count.congr
  intro i
  have eq : (l i).map (a i) = ((l i).map (fun x => x * g i * x⁻¹)).map (v i).act := by
    rw [List.map_map]
    rfl
  rw [eq,List.dedup_map_of_injective (v i).faithful,List.length_map]
  rfl

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
