module

public import GIMachine.Quartic.Solvable.Evaluate.Model

@[expose] public section

/-!
# Lists carrying auxiliary words

Indexed lookup reads a framed word. Sublist operations and Schreier
pruning can instead request a word by its unique faithful permutation,
even when the list contains repeated elements.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).v.G}

structure Tagged (Γ : Context α) (M : α → Model) (s : ∀ a, List (M a).v.G) : Prop where
  perms : PermList Γ (fun a => (s a).map (M a).v.act)
  tags : Word Γ (fun a => (M a).tags (s a))

theorem tags_map {I : α → Type} (l : ∀ a, List (I a))
    (f : ∀ a, I a → (M a).v.G) (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin fun a => (l a).length)
      (fun z => (M z.1).tag (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => (M a).tags ((l a).map (f a))) := by
  apply (Restrict.flatMap_word (l := l)
    (f := fun a i => Driver.frame ((M a).tag (f a i))) hl (Fields.frame_word hf)).congr
  intro a
  simp only [Model.tags, Aligned.Common.fields, List.flatMap_map]

theorem tags_join {I : α → Type} (l : ∀ a, List (I a))
    (f : ∀ a, I a → List (M a).v.G) (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin fun a => (l a).length)
      (fun z => (M z.1).tags (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => (M a).tags ((l a).flatMap (f a))) := by
  apply (Restrict.flatMap_word (l := l) (f := fun a i => (M a).tags (f a i)) hl hf).congr
  intro a
  simp only [Model.tags, Aligned.Common.fields, List.flatMap_map, List.flatMap_assoc]

namespace Tagged

theorem read (hw : Word Γ (fun a => (M a).pack (s a))) : Tagged Γ M s :=
  ⟨(readPair hw).1,(readPair hw).2⟩

theorem make (hp : PermList Γ (fun a => (s a).map (M a).v.act))
    (ht : Word (Γ.bindFin fun a => (s a).length)
      (fun z => (M z.1).tag ((s z.1).get z.2))) : Tagged Γ M s := by
  refine ⟨hp,?_⟩
  apply (tags_map (M := M) s (fun _ => id) (Probe.length _ _ hp) ht).congr
  intro a
  rw [List.map_id]

theorem one (o : Operations Γ M) : Tagged Γ M (fun _ => [1]) := by
  constructor
  · apply Word.congr ((PermList.empty _).cons (Scan.Table.identity o.degree))
    intro a
    simp only [List.map_cons,List.map_nil,map_one]
  · apply (Fields.frame_word o.one).congr
    intro a
    simp only [Model.tags, Aligned.Common.fields, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

variable (h : Tagged Γ M s)
include h

theorem pack : Word Γ (fun a => (M a).pack (s a)) :=
  writePair h.perms h.tags

theorem count : Num Γ (fun a => (s a).length) := Probe.length _ _ h.perms

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Tagged Δ (fun b => M (e b)) (fun b => s (e b)) :=
  ⟨Word.pull h.perms e r hr,h.tags.pull e r hr⟩

theorem liftFin (n : α → ℕ) : Tagged (Γ.bindFin n) (fun z => M z.1) (fun z => s z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem get {i : ∀ a, Fin (s a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (M a).tag ((s a).get (i a))) := by
  apply (Fields.read_word h.tags hi).congr
  intro a
  rw [Model.tags, Fields.read_fields _ _ (by simp), List.getElem_map]
  rfl

theorem entries :
    Word (Γ.bindFin fun a => (s a).length) (fun z => (M z.1).tag ((s z.1).get z.2)) :=
  (h.liftFin fun a => (s a).length).get (i := Sigma.snd) (Num.finIndex Γ _)

theorem select (o : Operations Γ M) (g : ∀ a, (M a).v.G)
    (hg : Scan.Table Γ (fun a => (M a).v.act (g a))) (mem : ∀ a, g a ∈ s a) :
    Word Γ (fun a => (M a).tag (g a)) := by
  let n := fun a => (s a).length
  let q := fun a y => decide (y = g a)
  have matchBit : Num (Γ.bindFin n)
      (fun z => bit (q z.1 ((s z.1).get z.2) = true)) := by
    have dist := (Probe.read _ _ o.degree h.perms).distance_num (hg.liftFin n) (o.degree.liftFin n)
    apply (bit_isZero dist).congr
    intro z
    rw [Scan.distance_eq, (M z.1).v.faithful.eq_iff]
    exact congrArg bit (propext ⟨fun he => decide_eq_true he,fun he => of_decide_eq_true he⟩)
  have hit (a : α) : (s a).find? (q a) = some (g a) := by
    cases e : (s a).find? (q a) with
    | none => exact (List.find?_eq_none.mp e _ (mem a) (decide_eq_true rfl)).elim
    | some y => exact congrArg some (of_decide_eq_true (List.find?_some (p := q a) e))
  obtain ⟨i,hi,eq⟩ := find_some (l := s) (q := q) h.count matchBit hit
  exact (h.get (i := i) hi).congr fun a => congrArg (M a).tag (eq a)

theorem subset (o : Operations Γ M) (ht : PermList Γ (fun a => (t a).map (M a).v.act))
    (sub : ∀ a, t a ⊆ s a) : Tagged Γ M t := by
  let n := fun a => (t a).length
  exact make ht ((h.liftFin n).select (o.liftFin n) (fun z => (t z.1).get z.2)
    (Probe.read _ _ o.degree ht) (fun z => sub z.1 (List.get_mem _ _)))

end Tagged

end GI.RAM.Quartic.Evaluate
