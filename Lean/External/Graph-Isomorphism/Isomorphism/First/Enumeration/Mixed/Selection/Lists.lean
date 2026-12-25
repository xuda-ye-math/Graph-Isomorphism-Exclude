module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Colors

@[expose] public section

/-!
# Ordered mask lists and indexed tables
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {A : α → Board} {n m : α → ℕ} {I : ∀ i, Finset (A i).X}

theorem leBit (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun i => bit (n i ≤ m i)) := by
  apply (hn.iteLe hm (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem concat (p : ∀ i, Fin (n i) → List (Finset (A i).X)) (hn : Num Γ n)
    (h : Cover.Roster (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => p z.1 z.2)) :
    Cover.Roster Γ A (fun i => (List.finRange (n i)).flatMap (p i)) := by
  have r := Archive.combine (f := id) (fun i j => (p i j).map (A i).code) h hn
  exact r.congr fun _ => List.map_flatMap.symm

theorem append {l r : ∀ i, List (Finset (A i).X)}
    (h : Cover.Roster Γ A l) (g : Cover.Roster Γ A r) :
    Cover.Roster Γ A (fun i => l i ++ r i) :=
  (Archive.Records.append h g).congr (fun _ => List.map_append.symm)

theorem empty (Γ : Context α) (A : α → Board) :
    Cover.Roster Γ A (fun _ => []) := Archive.none _ id

def Sheet (Γ : Context α) (A : α → Board) {n : α → ℕ}
    (f : ∀ i, Fin (n i) → Finset (A i).X) :=
  Archive.Records Γ id (fun i => List.ofFn ((A i).code ∘ f i))

namespace Sheet

variable {f : ∀ i, Fin (n i) → Finset (A i).X}

theorem make (hn : Num Γ n)
    (h : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => f z.1 z.2)) : Sheet Γ A f :=
  Archive.array (f := id) (xs := fun i => (A i).code ∘ f i) hn h

variable (h : Sheet Γ A f)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Sheet Δ (A ∘ e) (fun i => f (e i)) :=
  Archive.Records.pull h e k he

theorem liftFin (m : α → ℕ) : Sheet (Γ.bindFin m) (A ∘ Sigma.fst) (fun z => f z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ n :=
  (Archive.Records.count h).congr fun _ => List.length_ofFn

theorem read (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Shown Γ A (fun i => f i (j i)) :=
  Archive.Records.index (f := id) (xs := fun i => (A i).code ∘ f i) h j hj

theorem all : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => f z.1 z.2) :=
  (h.liftFin n).read Sigma.snd (Num.finIndex Γ n)

end Sheet

abbrev numbers (k : ℕ) : Board where
  X := Fin k
  d := Positions.numbers k

theorem slot_numbers {k : ℕ} (i : Fin k) :
    (numbers k).slot (Fin.cast (Fintype.card_fin k).symm i) = i := by
  change (List.finRange k).get ⟨i.val,by simp⟩ = i
  rw [List.get_eq_getElem,List.getElem_finRange]
  rfl

theorem mem_number {J : ∀ i, Finset (Fin (n i))} (h : Shown Γ (numbers ∘ n) J)
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (j i ∈ J i)) :=
  (Shown.atSlot h (fun i => Fin.cast (Fintype.card_fin (n i)).symm (j i)) hj).congr
    (fun i => congrArg (fun x : Fin (n i) => bit (x ∈ J i)) (slot_numbers (j i)))

theorem indexed (hn : Num Γ n) (hp : Num Γ (fun i => 2^n i)) (hm : Num Γ m) :
    Cover.Roster Γ (numbers ∘ n) (fun i => Subset.choices (List.finRange (n i)) (m i)) :=
  Cover.choices (A := numbers ∘ n) (hn.congr fun _ => (Fintype.card_fin _).symm)
    (hp.congr fun _ => congrArg (fun k : ℕ => 2^k) (Fintype.card_fin _).symm) hm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
