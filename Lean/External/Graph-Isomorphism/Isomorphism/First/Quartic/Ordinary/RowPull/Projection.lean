module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Blocks

@[expose] public section

/-!
# Projecting a state to one of the two ordinary sides

The two visible projections are adjacent blocks of equal size.
Reading their tables requires no inverse on group elements. All
generator occurrences, including repeated entries, are retained.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α}
    {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (u v : ∀ i, G i →* Perm (m i)) (z : ∀ i, GeneratorCoset (G i))

theorem split (hm : Num Γ m)
    (h : Word Γ (fun i => Pullback.coset
      ((Lift.block (m i) (m i)).comp ((u i).prod (v i))) (z i))) :
    Word Γ (fun i => Pullback.coset (u i) (z i)) ∧
    Word Γ (fun i => Pullback.coset (v i) (z i)) := by
  let l := fun i => (z i).generators.map ((u i).prod (v i))
  let r := fun i => ((u i).prod (v i)) (z i).rep
  have hj : Word Γ (fun i => Layers.Pair.joined (l i) (r i)) := by
    apply h.congr
    intro i
    simp only [Layers.Pair.joined,l,List.map_map]
    rfl
  obtain ⟨gs,rep⟩ := Layers.Pair.unpack (l := l) (r := r) hm
    (Layers.Pair.expand (l := l) (r := r) hm hj)
  have cols := gs.entries hm hm
  have fst := Atom.Probe.mapTables (l := l) (n := m) (fun _ => Prod.fst) gs.count cols.left
  have snd := Atom.Probe.mapTables (l := l) (n := m) (fun _ => Prod.snd) gs.count cols.right
  constructor
  · apply Word.congr (Word.append fst rep.left)
    intro i
    simp only [l,List.map_map]
    rfl
  · apply Word.congr (Word.append snd rep.right)
    intro i
    simp only [l,List.map_map]
    rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

