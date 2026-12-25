module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Coordinates
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Mask

@[expose] public section

/-!
# The row digits of the mixed chart

Use four binary subset indices on each active slot and one spectral
index on each other slot. On an unrecognized active slot each index
has radix one. All radices are positive, including for empty alphabets.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective

structure Digit (I : Type) where
  count : ℕ
  [ne : NeZero count]
  key : Fin count ≃ I

attribute [instance] Digit.ne

namespace Digit

def singleton {I : Type} (a : I) (h : ∀ x : I, a = x) : Digit I where
  count := 1
  key :=
    { toFun := fun _ => a
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := h }

variable {X J : Type}

def axes (s : List X) (t : List J) : List (X × Fin 4 ⊕ J) :=
  (s ×ˢ List.finRange 4).map Sum.inl ++ t.map Sum.inr

theorem axes_spec [Fintype X] [Fintype J] {s : List X} {t : List J}
    (hs : Listing s) (ht : Listing t) : Listing (axes s t) := by
  classical
  have hf : ∀ i, i ∈ axes s t := by
    rintro (⟨x,k⟩ | j)
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨x,k⟩,List.mem_product.mpr ⟨hs.full _,List.mem_finRange _⟩,rfl⟩)
    exact List.mem_append_right _ (List.mem_map_of_mem (ht.full j))
  refine ⟨List.nodup_iff_length_dedup_eq.mpr ?_,hf⟩
  have hu : (axes s t).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hf i)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,hu,Finset.card_univ]
  simp [axes,List.length_product,hs.length,ht.length]

end Digit
end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates Decompose.Effective

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] (C : N.Chief)
    (main : GI.CFSG.Factors) (i : C.activeSlots)

abbrev chosenWidth (hi : C.needsLetters i) := (C.alternatingSlot main i hi).width

omit [Nontrivial N.V] in
theorem chosenWidth_le (hi : C.needsLetters i) :
    C.chosenWidth main i hi ≤ C.letterCount i main hi :=
  (C.alternatingSlot main i hi).width_le.trans_eq (Nat.card_fin _)

def subsetDigit (hi : C.needsLetters i) : Digit ((C.simpleSlots main).pieces i).I where
  count := (Binary.labels (C.letterCount i main hi) (C.chosenWidth main i hi)).length
  ne := ⟨(Binary.labels_nonempty _ _ (C.chosenWidth_le main i hi)).ne'⟩
  key := (Binary.labels_spec _ _).orderEquiv.trans
    (((C.simpleSlots main).optional i).read hi).symm

def activeDigit : Digit ((C.simpleSlots main).pieces i).I :=
  if hi : C.needsLetters i then C.subsetDigit main i hi
  else Digit.singleton (((C.simpleSlots main).optional i).decode.symm (fun h => (hi h).elim))
    (fun _ => (C.simpleSlots main).ext i (fun h => (hi h).elim))

abbrev axes := Digit.axes C.activeRows C.lineSlots

omit [Nontrivial N.V] in
theorem axes_spec : Listing C.axes := Digit.axes_spec C.activeRows_spec C.lineSlots_spec

def radix : (C.activeSlots × Fin 4 ⊕ C.otherSlots) → ℕ
  | .inl x => (C.activeDigit main x.1).count
  | .inr j => C.lineCount j

instance radix_ne : ∀ x, NeZero (C.radix main x)
  | .inl x => (C.activeDigit main x.1).ne
  | .inr j => C.lineCount_ne j

abbrev jointRows := indices (C.radix main) C.axes

theorem jointRows_spec : Listing (C.jointRows main) := indices_listing _ C.axes_spec

end GI.Vector.Affine.Frame.Chief

end
