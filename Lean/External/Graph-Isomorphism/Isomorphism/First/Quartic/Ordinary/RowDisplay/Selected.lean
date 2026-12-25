module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Joined

@[expose] public section

/-!
# Sifting a row and its complement

Each mark belongs to exactly one row. Thus a test of its owner is
enough to emit precisely the selected subsequence of the ordered list.
The indices of the retained marks are offset by the cover degree.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α : Type} {Γ : Formula.Context α}

abbrev atIndex {n : ℕ} (i : Fin (List.finRange n).length) := (List.finRange n).get i

theorem index_value (n : α → ℕ) :
    Num (Γ.bindFin fun i => (List.finRange (n i)).length)
      (fun j => (atIndex j.2).val) := by
  apply (Num.finIndex Γ _).congr
  intro j
  simp only [atIndex,List.get_eq_getElem,List.getElem_finRange]
  rfl

theorem collect {n m : α → ℕ}
    (f : ∀ i, Fin (n i) → List (Perm (m i))) (hn : Num Γ n)
    (h : PermList (Γ.bindFin fun i => (List.finRange (n i)).length)
      (fun j => f j.1 (atIndex j.2))) :
    PermList Γ (fun i => (List.finRange (n i)).flatMap (f i)) :=
  Atom.Probe.collect (l := fun i => List.finRange (n i)) f
    (hn.congr fun _ => List.length_finRange.symm) h

theorem other (p : Panel) (a : Fin p.k) :
    p.x.input.other a = (List.finRange p.n).filter (fun y => decide (p.x.P.owner y ≠ a)) := by
  unfold Input.other Input.region
  apply congrArg (fun f => (List.finRange p.n).filter f)
  funext y
  apply Bool.eq_iff_iff.mpr
  simp [Presented.input]

namespace Known

variable {p : α → Panel} (h : Known Γ p)
include h

theorem select (f : ∀ i, Fin (p i).n → Bool)
    (hf : Num (Γ.bindFin fun i => (List.finRange (p i).n).length)
      (fun j => if f j.1 (atIndex j.2) then 1 else 0)) :
    Word Γ (fun i => Codec.nat.list.put ((p i).numbered
      ((List.finRange (p i).n).filter (f i)))) := by
  let n := fun i => (List.finRange (p i).n).length
  have hx := (h.degree.liftFin n).add (index_value (fun i => (p i).n))
  apply (Atom.Pointwise.select (l := fun i => List.finRange (p i).n)
    f (fun i y => Codec.nat.put ((p i).m + y.val))
    (h.marks.congr fun _ => List.length_finRange.symm) hf hx.put).congr
  intro i
  rw [numbered_eq]
  change _ = Codec.nat.put (List.map _ _).length ++ (List.map _ _).flatMap Codec.nat.put
  rw [List.length_map,List.flatMap_map]

theorem test (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Num (Γ.bindFin fun i => (List.finRange (p i).n).length)
      (fun j => bit ((p j.1).x.P.owner (atIndex j.2) = a j.1)) := by
  let n := fun i => (List.finRange (p i).n).length
  have hy := (h.liftFin n).owner (fun j => atIndex j.2) (index_value _)
  exact (bit_eq_num hy (ha.liftFin n)).congr fun _ => congrArg bit (propext Fin.val_inj)

theorem points (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => Codec.nat.list.put ((p i).numbered ((p i).x.input.points (a i)))) := by
  apply h.select (fun i => (p i).x.input.incidence (a i))
  apply (h.test a ha).congr
  intro j
  simp only [Presented.input,decide_eq_true_eq]
  split
  · exact bit_true ‹_›
  · exact bit_false ‹_›

theorem complement (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => Codec.nat.list.put ((p i).numbered ((p i).x.input.other (a i)))) := by
  have ht := bit_not (h.test a ha)
  apply Word.congr (h.select (fun i y => decide ((p i).x.P.owner y ≠ a i)) ?_)
  · intro i
    rw [other]
  apply ht.congr
  intro j
  simp only [decide_eq_true_eq]
  split
  · exact bit_true ‹_›
  · exact bit_false ‹_›

theorem rowGens (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((p i).x.input.rowGens (a i)).map (p i).u) :=
  h.fix _ h.cover _ (h.points a ha)

theorem support (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((p i).x.input.support (a i)).map (p i).u) :=
  h.fix _ h.cover _ (h.complement a ha)

theorem relations : PermList Γ (fun i => (p i).x.relations.map (p i).x.permutation) := by
  let n := fun i => (List.finRange (p i).k).length
  have g := h.liftFin n
  have hr := g.lift_list _ (g.support (fun j => atIndex j.2) (index_value _))
  apply Word.congr (collect (fun i a => ((p i).x.localRelations a).map
    (p i).x.permutation) h.rows hr)
  intro i
  simp only [Presented.relations,List.map_flatMap]

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

