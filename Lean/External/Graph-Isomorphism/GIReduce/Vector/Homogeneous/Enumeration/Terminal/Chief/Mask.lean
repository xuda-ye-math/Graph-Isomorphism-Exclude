module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Digits
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Slot

@[expose] public section

/-!
# Binary order on the retained subsets

The list of all binary rows has length two to the alphabet size.
Filtering by weight yields a definite numbering of the subsets used
by one of the four projections. The list also covers the empty subset.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {X : Type} {xs : List X}

noncomputable def Listing.orderEquiv (h : Listing xs) : Fin xs.length ≃ X :=
  Equiv.ofBijective xs.get ⟨fun _ _ e => h.nodup.get_inj_iff.mp e,
    fun x => List.mem_iff_get.mp (h.full x)⟩

namespace Binary

variable (n : ℕ)

abbrev rows := indices (fun _ : Fin n => 2) (List.finRange n)

theorem rows_spec : Listing (rows n) :=
  indices_listing _ ⟨List.nodup_finRange _,List.mem_finRange⟩

theorem rows_length : (rows n).length = 2 ^ n := by
  rw [rows,digits_length]
  simp

def subset (r : Fin n → Fin 2) : Finset (Fin n) := Finset.univ.filter fun x => r x = 1

theorem member (r : Fin n → Fin 2) (x : Fin n) : x ∈ subset n r ↔ r x = 1 := by
  simp [subset]

theorem injective : Function.Injective (subset n) := by
  intro r s e
  funext x
  have h : r x = 1 ↔ s x = 1 := by rw [← member,← member,e]
  omega

theorem onto : Function.Surjective (subset n) := by
  intro B
  refine ⟨fun x => if x ∈ B then 1 else 0,?_⟩
  ext x
  simp [subset]

variable (t : ℕ)

def selected :=
  ((rows n).map (subset n)).filter (fun B => B.card == t)

theorem selected_mem (B : Finset (Fin n)) : B ∈ selected n t ↔ B.card = t := by
  rw [selected,List.mem_filter,beq_iff_eq]
  obtain ⟨r,hr⟩ := onto n B
  exact and_iff_right (List.mem_map.mpr ⟨r,(rows_spec n).full r,hr⟩)

abbrev SetAt := ↥(Finset.univ.powersetCard t : Finset (Finset (Fin n)))

def labels : List (SetAt n t) :=
  (selected n t).attach.map fun B => ⟨B.val,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(selected_mem _ _ _).mp B.property⟩⟩

theorem values : (labels n t).map Subtype.val = selected n t := by
  rw [labels,List.map_map]
  exact (List.attach_map_val (l := selected n t) (f := id)).trans (List.map_id _)

theorem labels_spec : Listing (labels n t) := by
  have h : ((labels n t).map Subtype.val).Nodup := by
    rw [values]
    exact ((rows_spec n).nodup.map (injective n)).filter _
  refine ⟨List.Nodup.of_map _ h,fun B => ?_⟩
  have hB : B.val ∈ (labels n t).map Subtype.val := by
    rw [values,selected_mem]
    exact (Finset.mem_powersetCard.mp B.property).2
  obtain ⟨D,hD,hDB⟩ := List.mem_map.mp hB
  exact (Subtype.ext hDB : D = B) ▸ hD

theorem labels_length : (labels n t).length = n.choose t := by
  rw [(labels_spec n t).length]
  simp [SetAt]

theorem labels_nonempty (h : t ≤ n) : 0 < (labels n t).length := by
  rw [labels_length]
  exact Nat.choose_pos h

end Binary
end GI.Vector.Coordinates.Decompose.Effective
