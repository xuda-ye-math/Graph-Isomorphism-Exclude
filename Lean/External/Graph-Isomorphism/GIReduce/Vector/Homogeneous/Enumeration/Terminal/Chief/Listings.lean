module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.PositionRoster

@[expose] public section

/-!
# Ordered mixed positions for an arbitrary slot partition

Moving positions come first. The remaining positions are retained
letters on the large slots. Repeated entries in either input list do
not affect completeness.
-/

namespace GI.Vector.Coordinates.SlotSplit

open GI.Vector.Source.Atoms Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X}
    (D : SlotSplit π) (xs : List X) (hxs : ∀ x, x ∈ xs)

noncomputable def smallList : List D.Small :=
  (xs.filterMap fun x => if h : ¬D.large x then some ⟨x,h⟩ else none).dedup

noncomputable def bigList : List D.Big :=
  (xs.filterMap fun x => if h : D.large x then some ⟨x,h⟩ else none).dedup

include hxs in
theorem smallList_full (x : D.Small) : x ∈ D.smallList xs :=
  List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x.val,hxs x.val,dite_eq_left x.property⟩)

include hxs in
theorem bigList_full (x : D.Big) : x ∈ D.bigList xs :=
  List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x.val,hxs x.val,dite_eq_left x.property⟩)

theorem smallList_nodup : (D.smallList xs).Nodup := List.nodup_dedup _

theorem smallList_length : (D.smallList xs).length ≤ xs.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

variable {Ω : D.Big → Type} [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (ls : ∀ i : D.Big, List (Ω i)) (hls : ∀ i x, x ∈ ls i)

noncomputable def positionLetters : List (Σ b, LetterType B b) :=
  (D.bigList xs).flatMap fun i =>
    ((ls i).filterMap (keepLetter (B i))).map fun x => ⟨⟨i,x.1⟩,x.2⟩

include hxs hls in
theorem positionLetters_full (x : Σ b, LetterType B b) :
    x ∈ D.positionLetters xs B ls := by
  rcases x with ⟨⟨i,c⟩,x⟩
  refine List.mem_flatMap.mpr ⟨i,D.bigList_full xs hxs i,List.mem_map.mpr ⟨⟨c,x⟩,?_,rfl⟩⟩
  exact List.mem_filterMap.mpr ⟨x.val,hls i x.val,keepLetter_some (B i) ⟨c,x⟩⟩

noncomputable def positions : List (D.Small ⊕ (Σ b, LetterType B b)) :=
  ((D.smallList xs).map Sum.inl ++ (D.positionLetters xs B ls).map Sum.inr).dedup

include hxs hls in
theorem positions_full (x : D.Small ⊕ (Σ b, LetterType B b)) : x ∈ D.positions xs B ls := by
  apply List.mem_dedup.mpr
  rcases x with (x|x)
  · exact List.mem_append_left _ (List.mem_map_of_mem (D.smallList_full xs hxs x))
  exact List.mem_append_right _ (List.mem_map_of_mem (D.positionLetters_full xs hxs B ls hls x))

theorem positions_nodup : (D.positions xs B ls).Nodup := List.nodup_dedup _


end GI.Vector.Coordinates.SlotSplit
