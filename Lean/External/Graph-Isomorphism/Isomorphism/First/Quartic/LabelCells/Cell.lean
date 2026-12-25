module

public import Isomorphism.First.Quartic.LabelCells.Impose
public import GIMachine.First.Quartic.LabelCells.Move

@[expose] public section

/-!
# One raw labelled cell

The incoming record contains a generator list, two representatives
and one inherited answer. Only the inherited answer needs a compactness
hypothesis. The transporter is compressed by construction.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.LabelCells GI.Tables GI.Tables.Label
open GI.RAM.First.Quartic.Restriction (request)
open GI.RAM.First.Listed.Merge (stream)

universe u

variable {ι : Type u} (D : ι → Domain) {I J : ι → Type} {P : ∀ i, Subgroup (D i).H}
    (L : ∀ i, Side (D i).H (I i)) (B : ∀ i, Side (D i).H (J i))
    (c : ∀ i, Grid (D i).H (I i) (J i)) (p : ∀ i, Label.Name (P i))
    (u : ∀ i, I i × (D i).H) (v : ∀ i, J i × (D i).H)

def parts (i : ι) : List (Answer (D i).H) :=
  [c i (u i).1 (v i).1,
    (p i).move (D i).S ((u i).2 * (L i).label (u i).1) ((v i).2 * (B i).label (v i).1)]

theorem cell_data :
    Transform (fun i => pair (D i).header
      (request (D i).S.base (L i) (B i) (c i) (p i) (u i) (v i)))
      (fun i => pair (D i).header (stream (D i).S.base (parts D L B c p u v i))) := by
  intro α Γ e h
  obtain ⟨hd,rest⟩ := readPair h
  have hn := (read_header (D := D ∘ e) hd).1
  unfold First.Quartic.Restriction.request at rest
  obtain ⟨hl,rest⟩ := readPair rest
  obtain ⟨hx,rest⟩ := readPair rest
  obtain ⟨hy,hc⟩ := readPair rest
  unfold First.Quartic.Restriction.perms at hl
  unfold First.Quartic.Restriction.fragment at hx hy
  have hm := transport_word hn hl hx hy
  refine (writePair hd ((Formula.Num.const Γ 2).put.append (hc.append hm))).congr (fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [First.Listed.Merge.stream_eq,parts,List.flatMap_cons,List.flatMap_singleton]
  simp only [List.length_cons,List.length_nil]
  rw [← move_eq (D (e i)).S (p (e i))]
  rfl

theorem cell (hc : ∀ i, Compact (D i).B.p (c i (u i).1 (v i).1)) :
    Run (fun i => (D i).B)
      (fun i => pair (D i).header (request (D i).S.base (L i) (B i) (c i) (p i) (u i) (v i)))
      (fun i => (D i).wire (((p i).cell (D i).S (D i).B.r (D i).B.t (D i).B.hd
        (L i) (B i) (c i) (u i) (v i)).run (D i).B.f))
      (fun i => ((p i).cell (D i).S (D i).B.r (D i).B.t (D i).B.hd
        (L i) (B i) (c i) (u i) (v i)).requests (D i).B.f) := by
  have compact : ∀ i, ∀ z ∈ parts D L B c p u v i, Compact (D i).B.p z := by
    intro i
    rw [parts,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨hc i,(p i).move_compact _ _ _,fun _ h => False.elim (List.not_mem_nil h)⟩
  exact (impose D _ compact).after (cell_data D L B c p u v)

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
