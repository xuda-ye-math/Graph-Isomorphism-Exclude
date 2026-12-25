module

public import Isomorphism.First.Quartic.Ordinary.RowTwin.Matched

@[expose] public section

/-!
# Projecting the full ordered list of paired generators

The first part consists of matched generators. Each independent
generator appended for the second kernel acts trivially in the first
projection. Such entries remain in the list, so both columns can
subsequently be combined entry by entry.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

section

variable (p : Panel) (A B : p.x.Side)

theorem first_column :
    (A.pairNumbered B).gens.map (A.E.permutation.comp (A.left B)) =
      A.E.complete.map A.E.permutation ++ B.E.pieces.map (fun _ => 1) := by
  change (Service.liftList (A.Pairs B) (A.joined B) (A.joined_eq B).le).map
    ((fun t : A.Hull × B.Hull => A.E.permutation t.1) ∘ (A.Pairs B).subtype) = _
  rw [← List.map_map,Service.liftList_map]
  simp only [Presented.Side.joined,Presented.Side.matched,productGenerators,List.map_nil,
    List.nil_append,List.map_append,List.map_map,Function.comp_def,MonoidHom.inr_apply,map_one]

theorem second_column :
    (A.pairNumbered B).gens.map (B.E.permutation.comp (A.right B)) =
      (A.E.complete.map fun g => B.E.permutation (B.pick (A.read g))) ++
        B.E.pieces.map B.E.permutation := by
  change (Service.liftList (A.Pairs B) (A.joined B) (A.joined_eq B).le).map
    ((fun t : A.Hull × B.Hull => B.E.permutation t.2) ∘ (A.Pairs B).subtype) = _
  rw [← List.map_map,Service.liftList_map]
  simp only [Presented.Side.joined,Presented.Side.matched,productGenerators,List.map_nil,
    List.nil_append,List.map_append,List.map_map,Function.comp_def,MonoidHom.inr_apply]

end

namespace Known

variable (A B : ∀ i, (p i).x.Side)
    (hA : Known Γ (fun i => (p i).side (A i)))
    (hB : Known Γ (fun i => (p i).side (B i)))
include hA hB

theorem firstColumn :
    PermList Γ (fun i => ((A i).pairNumbered (B i)).gens.map
      ((A i).E.permutation.comp ((A i).left (B i)))) := by
  let l := fun i => (B i).E.pieces
  have count := Atom.Probe.count (l := l) (f := fun i => (B i).E.permutation) hB.grouped.pieces
  have one := Atom.Probe.mapTables (l := l) (n := fun i => (p i).s + (p i).n)
    (fun _ _ => 1) count (Scan.Table.identity ((hA.topDegree.add hA.marks).liftFin _))
  apply Word.congr (hA.grouped.complete.append one)
  intro i
  exact congrArg (Codec.permutation _).list.put (first_column (p i) (A i) (B i)).symm

theorem secondColumn :
    PermList Γ (fun i => ((A i).pairNumbered (B i)).gens.map
      ((B i).E.permutation.comp ((A i).right (B i)))) := by
  apply Word.congr ((matched A B hA hB).append hB.grouped.pieces)
  intro i
  exact congrArg (Codec.permutation _).list.put (second_column (p i) (A i) (B i)).symm

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

