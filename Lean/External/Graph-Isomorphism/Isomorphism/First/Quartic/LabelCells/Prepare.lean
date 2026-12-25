module

public import Isomorphism.First.Quartic.LabelCells.Fold
public import GIReduce.Table.Fixed.Impose

@[expose] public section

/-!
# Input conversion for a scoped intersection

The visible generator lists supply the ambient packet and both initial
answers. The suffix is a single frame for the subgroup constraint.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.LabelCells GI.Tables GI.RAM.Formula
open GI.RAM.First.Listed (bundle)
open GI.RAM.First.Listed.Merge (stream)

theorem prepared_eq (D : Domain) (l : List (Answer D.H)) :
    source D.B (D.S.operands l) =
      pair (blank D.B.p (D.B.W.gens.map D.B.W.action))
        (pair (bundle D.S.base l ++ Driver.frame (First.Listed.wire D.S.base (Orbit.start D.S.base)))
          (First.Listed.wire D.B.W (Orbit.start D.B.W))) := by
  have hw (a : Answer D.H) : First.Listed.wire D.B.W (D.S.send a) = First.Listed.wire D.S.base a := D.wire_send a
  have h : bundle D.B.W (l.map D.S.send) = bundle D.S.base l := by
    simp only [bundle,← List.map_reverse,List.flatMap_map,hw]
  rw [source,Fixed.Scope.operands,List.map_cons,First.Listed.bundle_cons,h,hw,
      D.B.initial,blank_eq]
  rfl

universe u

theorem read_header {α : Type} {Γ : Context α} {D : α → Domain}
    (h : Word Γ (fun i => (D i).header)) :
    Num Γ (fun i => (D i).B.p) ∧
      First.Image.PermList Γ (fun i => (D i).B.W.gens.map (D i).B.W.action) ∧
      First.Image.PermList Γ (fun i => (D i).S.base.gens.map (D i).S.base.action) := by
  unfold Domain.header Base.header at h
  simp only [List.append_assoc] at h
  obtain ⟨n,rest⟩ := readNat h
  exact ⟨n,readData n rest⟩

theorem prepare {ι : Type u} (D : ι → Domain) (l : ∀ i, List (Answer (D i).H)) :
    Transform (fun i => pair (D i).header (stream (D i).S.base (l i)))
      (fun i => source (D i).B ((D i).S.operands (l i))) := by
  intro α Γ e h
  obtain ⟨h,hx⟩ := readPair h
  obtain ⟨n,hw,hs⟩ := read_header (D := D ∘ e) h
  have z := writePair (blank_word n hw) (writePair
    ((stacked_word n hx).append (First.Listed.Pack.frame_word (start_word n hs)))
    (start_word n hw))
  refine z.congr (fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [prepared_eq,start_eq,start_eq,stacked_eq]

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
