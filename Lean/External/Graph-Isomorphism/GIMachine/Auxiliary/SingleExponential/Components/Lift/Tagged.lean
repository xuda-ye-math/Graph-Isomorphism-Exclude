module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Wire

@[expose] public section

/-!
# Reading a lift by the first matching projection

Different words can project to the same permutation. The lookup uses
the first hit in the original list and reads its tag at that index.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).E}

structure Tagged (Γ : Context α) (M : α → Model) (s : ∀ a, List (M a).E) : Prop where
  labels : PermList Γ (fun a => (s a).map (M a).label)
  tags : Word Γ (fun a => (M a).tags (s a))

theorem tags_map {I : α → Type} (l : ∀ a, List (I a)) (f : ∀ a, I a → (M a).E)
    (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin fun a => (l a).length)
      (fun z => (M z.1).tag (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => (M a).tags ((l a).map (f a))) := by
  apply (Restrict.flatMap_word (l := l)
    (f := fun a i => Driver.frame ((M a).tag (f a i))) hl (Fields.frame_word hf)).congr
  intro a
  simp only [Model.tags,Aligned.Common.fields,List.flatMap_map]

theorem tags_join {I : α → Type} (l : ∀ a, List (I a)) (f : ∀ a, I a → List (M a).E)
    (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin fun a => (l a).length)
      (fun z => (M z.1).tags (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => (M a).tags ((l a).flatMap (f a))) := by
  apply (Restrict.flatMap_word (l := l) (f := fun a i => (M a).tags (f a i)) hl hf).congr
  intro a
  simp only [Model.tags,Aligned.Common.fields,List.flatMap_map,List.map_flatMap,List.flatMap_assoc]

namespace Tagged

theorem read (h : Word Γ (fun a => (M a).pack (s a))) : Tagged Γ M s :=
  ⟨(readPair h).1,(readPair h).2⟩

theorem one (o : Operations Γ M) : Tagged Γ M (fun _ => [1]) := by
  constructor
  · apply Word.congr ((PermList.empty _).cons (Scan.Table.identity o.degree))
    intro a
    simp only [List.map_cons,List.map_nil,map_one]
  · apply (Fields.frame_word o.one).congr
    intro a
    simp only [Model.tags,Aligned.Common.fields,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]

variable (h : Tagged Γ M s)

include h

theorem pack : Word Γ (fun a => (M a).pack (s a)) := writePair h.labels h.tags

theorem projected : PermList Γ (fun a => ((M a).project (s a)).map (M a).v.act) := by
  apply Word.congr h.labels
  intro a
  simp only [Model.project,List.map_map]
  rfl

theorem count : Num Γ (fun a => (s a).length) :=
  h.labels.count.congr fun _ => List.length_map _

theorem weaken {f : β → α} (i : Inclusion Γ Δ f) : Tagged Δ (M ∘ f) (fun b => s (f b)) :=
  ⟨Word.weaken h.labels i,h.tags.weaken i⟩

theorem liftFin (n : α → ℕ) : Tagged (Γ.bindFin n) (M ∘ Sigma.fst) (fun z => s z.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem get {i : ∀ a, Fin (s a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (M a).tag ((s a).get (i a))) := by
  apply (Fields.read_word h.tags hi).congr
  intro a
  rw [Model.tags,Fields.read_fields _ _ (by simp),List.getElem_map]
  rfl

theorem entries :
    Word (Γ.bindFin fun a => (s a).length) (fun z => (M z.1).tag ((s z.1).get z.2)) :=
  (h.liftFin fun a => (s a).length).get (i := Sigma.snd) (Num.finIndex Γ _)

variable (o : Operations Γ M)

include o

theorem tables :
    Scan.Table (Γ.bindFin fun a => (s a).length) (fun z => (M z.1).label ((s z.1).get z.2)) :=
  Probe.entries (l := s) (f := fun a => (M a).label) h.labels o.degree

theorem pick (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (mem : ∀ a, g a ∈ (M a).project (s a)) :
    Word Γ (fun a => (M a).tag ((M a).pick (s a) (g a))) := by
  let n := fun a => (s a).length
  let test := fun a t => decide ((M a).down t = g a)
  have found : Num (Γ.bindFin n)
      (fun z => bit (test z.1 ((s z.1).get z.2) = true)) := by
    have dist := (h.tables o).distance_num (hg.liftFin n) (o.degree.liftFin n)
    apply (bit_isZero dist).congr
    intro z
    rw [Scan.distance_eq,Model.label,MonoidHom.comp_apply,(M z.1).v.faithful.eq_iff]
    exact congrArg bit (propext ⟨fun he => decide_eq_true he,fun he => of_decide_eq_true he⟩)
  obtain ⟨i,hi,eq⟩ := find_some (l := s) (q := test) h.count found
    (fun a => (M a).hit (s a) (mem a))
  exact (h.get (i := i) hi).congr fun a => congrArg (M a).tag (eq a)

theorem select (l : ∀ a, List (M a).v.G) (hl : PermList Γ (fun a => (l a).map (M a).v.act))
    (mem : ∀ a, l a ⊆ (M a).project (s a)) :
    Tagged Γ M (fun a => (M a).select (s a) (l a)) := by
  let n := fun a => (l a).length
  constructor
  · apply Word.congr hl
    intro a
    dsimp only
    conv_lhs => rw [← (M a).selected (s a) (mem a)]
    rw [Model.project,List.map_map]
    rfl
  · exact tags_map (M := M) l (fun a => (M a).pick (s a)) (Probe.length _ _ hl)
      ((h.liftFin n).pick (o.liftFin n) (fun z => (l z.1).get z.2)
        (Probe.read _ _ o.degree hl) (fun z => mem z.1 (List.get_mem _ _)))

end Tagged
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
