module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.AtomLabel
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Retained

@[expose] public section

/-!
# Position lists for the mixed action

Filter the slot list to obtain the moving positions. For each fixed
large slot read the four membership bits of each letter, discarding
the complement and the atoms of size less than five. A final duplicate
removal also permits repeated entries in either input list.
-/

namespace GI.Vector

namespace Source.Atoms

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (B : Fin 4 → Finset Ω)

def keepLetter (x : Ω) : Option (RetainedLetters B) :=
  if hx : pattern B x ≠ fun _ => false then
    let c : Color := ⟨pattern B x,hx⟩
    if h : 5 ≤ Fintype.card (Atom B c) then some ⟨⟨c,h⟩,x,rfl⟩ else none
  else none

theorem keepLetter_some (x : RetainedLetters B) : keepLetter B x.2.val = some x := by
  rcases x with ⟨⟨⟨c,hc⟩,h⟩,⟨x,hx⟩⟩
  change pattern B x = c at hx
  subst c
  simp only [keepLetter,dite_eq_left hc,dite_eq_left h]

end Source.Atoms

namespace Affine.Frame.Selection.AtomLabel

open GI.Vector.Source.Atoms

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K a R}
    {z : Selection A} {H : Subgroup N.G} [DecidableEq z.family.I]
    (D : z.AtomLabel H) (xs : List z.family.I) (hxs : ∀ x, x ∈ xs)

noncomputable def smallList : List D.Small :=
  (xs.filterMap fun x => if h : ¬D.split.large x then some ⟨x,h⟩ else none).dedup

noncomputable def bigList : List D.Big :=
  (xs.filterMap fun x => if h : D.split.large x then some ⟨x,h⟩ else none).dedup

include hxs in
theorem smallList_full (x : D.Small) : x ∈ D.smallList xs :=
  List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x.val,hxs x.val,dite_eq_left x.property⟩)

include hxs in
theorem bigList_full (x : D.Big) : x ∈ D.bigList xs :=
  List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x.val,hxs x.val,dite_eq_left x.property⟩)

theorem smallList_nodup : (D.smallList xs).Nodup := List.nodup_dedup _

theorem smallList_length : (D.smallList xs).length ≤ xs.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

variable (ls : ∀ i : D.Big, List (D.lettersAt i)) (hls : ∀ i x, x ∈ ls i)

noncomputable def positionLetters : List (Σ b, LetterType D.labels b) :=
  (D.bigList xs).flatMap fun i =>
    ((ls i).filterMap (keepLetter (D.labels i))).map fun x => ⟨⟨i,x.1⟩,x.2⟩

include hxs hls in
theorem positionLetters_full (x : Σ b, LetterType D.labels b) :
    x ∈ D.positionLetters xs ls := by
  rcases x with ⟨⟨i,c⟩,x⟩
  refine List.mem_flatMap.mpr ⟨i,D.bigList_full xs hxs i,List.mem_map.mpr ⟨⟨c,x⟩,?_,rfl⟩⟩
  exact List.mem_filterMap.mpr ⟨x.val,hls i x.val,keepLetter_some (D.labels i) ⟨c,x⟩⟩

noncomputable def positions : List (D.Small ⊕ (Σ b, LetterType D.labels b)) :=
  ((D.smallList xs).map Sum.inl ++ (D.positionLetters xs ls).map Sum.inr).dedup

include hxs hls in
theorem positions_full (x : D.Small ⊕ (Σ b, LetterType D.labels b)) : x ∈ D.positions xs ls := by
  apply List.mem_dedup.mpr
  rcases x with (x|x)
  · exact List.mem_append_left _ (List.mem_map_of_mem (D.smallList_full xs hxs x))
  exact List.mem_append_right _ (List.mem_map_of_mem (D.positionLetters_full xs hxs ls hls x))

theorem positions_nodup : (D.positions xs ls).Nodup := List.nodup_dedup _

include hxs hls in
theorem positions_length :
    (D.positions xs ls).length = Fintype.card D.Small +
      Fintype.card (Σ i, RetainedLetters (D.labels i)) := by
  have he : (D.positions xs ls).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (D.positions_full xs hxs ls hls x)
  rw [← List.toFinset_card_of_nodup (D.positions_nodup xs ls),he,Finset.card_univ,Fintype.card_sum]
  exact congrArg (Fintype.card D.Small + ·) (Fintype.card_congr
    (Equiv.sigmaAssoc (fun i (c : Large (D.labels i)) => Atom (D.labels i) c.val)))

end Affine.Frame.Selection.AtomLabel
end GI.Vector
