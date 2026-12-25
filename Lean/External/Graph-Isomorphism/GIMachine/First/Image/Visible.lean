module

public import GIMachine.First.Image.Normal
public import GIMachine.First.Image.Locate
public import GIReduce.Table.Fixed.Split.Search

@[expose] public section

/-!
# Visible normal subgroup tests

The permutation representation of an image subgroup is the inclusion.
It preserves membership and inclusion, and transports generator lists
through every conjugation and compression step.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula GI.Tables.Fixed

variable {α β : Type} {Γ : Context α} {d k : α → ℕ}
    {x : (a : α) → ImageTask (d a) (k a)}

structure Data (Γ : Context α) {d k : α → ℕ} (x : (a : α) → ImageTask (d a) (k a)) : Prop where
  size : Num Γ (fun a => (x a).b)
  bound : Num Γ (fun a => SplitWork.threshold (x a))
  ambient : PermList Γ (fun a => (x a).gens.map (x a).P.subtype)

abbrev Visible (Γ : Context α) {d k : α → ℕ} (x : (a : α) → ImageTask (d a) (k a))
    (l : (a : α) → List (x a).P) :=
  PermList Γ (fun a => (l a).map (x a).P.subtype)

abbrev Given (Γ : Context α) {d k : α → ℕ} (x : (a : α) → ImageTask (d a) (k a))
    (U : (a : α) → Node (x a)) := Visible Γ x (fun a => (U a).gens)

variable {U V : (a : α) → Node (x a)} {g : (a : α) → (x a).P}
    {l : (a : α) → List (x a).P}

namespace Data

theorem reindex (h : Data Γ x) (e : β → α) :
    Data (Γ.reindex e) (fun b => x (e b)) :=
  ⟨h.size.reindex e,h.bound.reindex e,h.ambient.reindex e⟩

theorem liftFin (h : Data Γ x) (m : α → ℕ) :
    Data (Γ.bindFin m) (fun z => x z.1) :=
  ⟨h.size.liftFin m,h.bound.liftFin m,h.ambient.liftFin m⟩

theorem bottom (Γ : Context α) (x : (a : α) → ImageTask (d a) (k a)) :
    Given Γ x (fun a => Node.bot (x a)) :=
  PermList.empty (fun a => (x a).b)

theorem grow (h : Data Γ x) (hu : Given Γ x U)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Given Γ x (fun a => (U a).grow (g a)) := by
  apply Word.congr (h.ambient.normal (hu.cons hg) h.size)
  intro a
  simp only [Node.grow]
  rw [normal_map _ (by rw [RightAction.toPerm_ofPerm]; exact (x a).P.subtype_injective)
    _ List.mem_finRange _ (x a).P.subtype_injective (Fintype.card_fin _)]
  rfl

theorem member (h : Data Γ x) (hu : Given Γ x U)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Num Γ (fun a => bit (g a ∈ (U a).group)) := by
  apply (hu.member (g := fun a => (x a).P.subtype (g a)) hg h.size).congr
  intro a
  rw [listGroup_map,(U a).generated,Subgroup.mem_map_iff_mem (x a).P.subtype_injective]

theorem included (h : Data Γ x) (hu : Given Γ x U) (hv : Given Γ x V) :
    Num Γ (fun a => bit ((U a).group ≤ (V a).group)) := by
  apply (hu.included hv h.size).congr
  intro a
  rw [listGroup_map,listGroup_map,(U a).generated,(V a).generated,
    Subgroup.map_le_map_iff_of_injective (x a).P.subtype_injective]

theorem test (h : Data Γ x) (hu : Given Γ x U)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Num Γ (fun a => bit ((Node.bot (x a)).test (U a) (g a) = true)) := by
  have hb := bottom Γ x
  have first := h.member hu (g := g) hg
  have second := bit_not (h.member hb (g := g) hg)
  have last := bit_not (h.included hu (h.grow hb (g := g) hg))
  apply (bit_and first (bit_and second last)).congr
  intro a
  rw [Node.test_iff]
  rfl

theorem seeds (h : Data Γ x) (hu : Given Γ x U) :
    Visible Γ x (fun a => (U a).seeds) := by
  apply Word.congr (hu.append (hu.commutators hu h.size))
  intro a
  simp only [Node.seeds,NormalList.commutators,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,commutatorElement_def,map_inv,map_mul]

theorem count (hl : Visible Γ x l) : Num Γ (fun a => (l a).length) :=
  hl.count.congr (fun _ => List.length_map _)

theorem entry (h : Data Γ x) (hl : Visible Γ x l)
    {i : (a : α) → Fin (l a).length} (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => ((l a).get (i a)).val) := by
  let j := fun a => (i a).cast (List.length_map (f := (x a).P.subtype)).symm
  apply Word.congr (hl.get h.size (i := j) hi)
  intro a
  simp [j]
  rfl

theorem test_at (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l)
    (i : (a : α) → Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit ((Node.bot (x a)).test (U a) ((l a).get (i a)) = true)) :=
  h.test hu (g := fun a => (l a).get (i a)) (h.entry hl (i := i) hi)

theorem tests (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l) :
    Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit ((Node.bot (x z.1)).test (U z.1) ((l z.1).get z.2) = true)) := by
  let m := fun a => (l a).length
  exact test_at (d := fun z : Σ a, Fin (m a) => d z.1)
    (k := fun z => k z.1) (x := fun z => x z.1) (U := fun z => U z.1)
    (l := fun z => l z.1) (Γ := Γ.bindFin m) (h.liftFin m)
    (PermList.liftFin hu m) (PermList.liftFin hl m) (fun z => z.2) (Num.finIndex Γ m)

theorem missed (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l) :
    Num Γ (fun a => bit ((Node.bot (x a)).find (U a) (l a) = none)) :=
  find_none (q := fun a => (Node.bot (x a)).test (U a)) (count hl) (h.tests hu hl)

theorem found (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l)
    (hs : ∀ a, (Node.bot (x a)).find (U a) (l a) = some (g a)) :
    Scan.Table Γ (fun a => (g a).val) := by
  obtain ⟨i,hi,e⟩ := find_some (q := fun a => (Node.bot (x a)).test (U a))
    (count hl) (h.tests hu hl) hs
  exact Word.congr (h.entry hl (i := i) hi) (fun a => by simp only [e])

end Data

end GI.RAM.First.Image
