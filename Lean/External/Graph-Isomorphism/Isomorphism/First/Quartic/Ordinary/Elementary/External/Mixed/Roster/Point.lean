module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Rank
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Enumerating the disjoint local regular domains

A domain point is encoded by two ranks, first the position and then
the index within its local roster. Concatenating the local lists in
position order is the actual order used by the mixed presentation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

def code (z : Cell) (p : z.Y.Point) :=
  Codec.nat.put (pos z p.val.1).val ++ (Codec.nat.put (row z p) ++ [])

abbrev Known (Γ : Formula.Context α) (x : α → Cell) (p : ∀ i, (x i).Y.Point) :=
  Word Γ (fun i => code (x i) (p i))

theorem pack {p : ∀ i, (x i).Y.Point}
    (a : Site Γ x (fun i => (p i).val.1))
    (b : Entry Γ x (fun i => (p i).val.1) (fun i => (p i).val.2)) :
    Known Γ x p :=
  (site.mp a).put.append (((entry (p := p)).mp b).put.append (Word.const _ []))

theorem unpack {p : ∀ i, (x i).Y.Point} (w : Known Γ x p) :
    Site Γ x (fun i => (p i).val.1) ∧
      Entry Γ x (fun i => (p i).val.1) (fun i => (p i).val.2) := by
  refine ⟨site.mpr (w.headField.congr fun _ => field_zero _ _),(entry (p := p)).mpr ?_⟩
  apply (w.field (Num.const _ 1)).congr
  intro i
  rw [code,show 1 = 0+1 from rfl,field_succ,field_zero]

theorem allEntries (z : ∀ i, (x i).X) :
    Entry (Γ.bindFin fun i => ((x i).D.localList (z i)).length) (x ∘ Sigma.fst)
      (fun i => z i.1) (fun i => (((x i.1).D.localList (z i.1)).get i.2).val) := by
  refine ⟨fun i => Fin.cast (List.length_map _).symm i.2,Num.finIndex _ _,?_⟩
  intro i
  simp only [Function.comp_apply,values,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

abbrev add (x : Cell) (z : x.X) (a : x.Y.locals (x.Y.color z)) : x.Y.Point :=
  x.Y.pointsEquiv.symm ⟨z,a⟩

theorem Access.slice (h : Access Γ x) (z : ∀ i, (x i).X) (hz : Site Γ x z) :
    Archive.Visible Γ (fun i => code (x i))
      (fun i => ((x i).D.localList (z i)).map (add (x i) (z i))) := by
  refine @Archive.map α Γ (fun i => (x i).Y.locals ((x i).Y.color (z i)))
    (fun i => (x i).Y.Point) (fun i => code (x i)) (fun i => (x i).D.localList (z i))
    (fun i => add (x i) (z i)) (h.length (here Γ) z hz) ?_
  exact pack (α := Σ i, Fin ((x i).D.localList (z i)).length)
    (Γ := Γ.bindFin fun i => ((x i).D.localList (z i)).length) (x := fun i => x i.1)
    (p := fun i => add (x i.1) (z i.1) (((x i.1).D.localList (z i.1)).get i.2))
    (hz.liftFin _) (allEntries z)

theorem Access.sheet (h : Access Γ x) :
    Archive.Visible Γ (fun i => code (x i)) (fun i => (x i).R.domain.points) := by
  exact @Archive.flatMap α Γ (fun i => (x i).X) (fun i => (x i).Y.Point)
    (fun i => code (x i)) (fun i => (x i).D.positions)
    (fun i z => ((x i).D.localList z).map (add (x i) z)) h.count
    (@Access.slice (Σ i, Fin (x i).D.positions.length)
      (Γ.bindFin fun i => (x i).D.positions.length) (fun i => x i.1)
      (h.weaken (under Γ _)) (fun i => (x i.1).D.positions.get i.2) (allSites (x := x)))

theorem Access.points (h : Access Γ x) : Num Γ (fun i => (x i).points) :=
  @Archive.Visible.count α Γ (fun i => (x i).Y.Point) (fun i => code (x i))
    (fun i => (x i).R.domain.points) h.sheet

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
