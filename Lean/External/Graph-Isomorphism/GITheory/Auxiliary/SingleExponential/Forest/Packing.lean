module

public import GITheory.Auxiliary.SingleExponential.Forest.LocalBank

@[expose] public section

/-!
# Comparing two disjoint collections of regions

Group the new regions by their unique old container. The total mass in
each container can only decrease. A local inequality on selected old
containers then adds across the whole collection, including containers
which disappear completely.
-/

namespace GI.Auxiliary.SingleExponential.Forest

variable {X : Type*} [DecidableEq X] {u : Finset X}
  {A U V : Finset (Finset X)}

def inside (V : Finset (Finset X)) (u : Finset X) := V.filter fun v => v ⊆ u

def Fits (V U : Finset (Finset X)) := ∀ v ∈ V, ∃ u ∈ U, v ⊆ u

structure Separate (V : Finset (Finset X)) : Prop where
  nonempty : ∀ v ∈ V, v.Nonempty
  disjoint : (↑V : Set (Finset X)).PairwiseDisjoint id

omit [DecidableEq X] in
theorem Separate.subset (h : Separate V) (ha : A ⊆ V) : Separate A :=
  ⟨fun _ hu => h.nonempty _ (ha hu),fun _ hu _ hv => h.disjoint (ha hu) (ha hv)⟩

theorem Separate.sum_inside (h : Separate V) (hle : ∀ v ∈ V, v ⊆ u) :
    (∑ v ∈ V, v.card) ≤ u.card := by
  have hs : V.biUnion id ⊆ u := by
    intro x hx
    obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
    exact hle _ hv hx
  exact (Finset.card_biUnion h.disjoint).symm.trans_le (Finset.card_le_card hs)

theorem Separate.inside_le (h : Separate V) (u : Finset X) :
    (∑ v ∈ inside V u, v.card) ≤ u.card :=
  (h.subset (Finset.filter_subset _ _)).sum_inside fun _ hv => (Finset.mem_filter.mp hv).2

theorem Separate.inside_wide (h : Separate V) (u : Finset X) :
    (∑ v ∈ inside V u, wide v.card) ≤ wide u.card :=
  (wide_sum _ Finset.card).trans (wide_mono (h.inside_le u))

theorem Separate.inside_square (h : Separate V) (u : Finset X) :
    (∑ v ∈ inside V u, v.card^2) ≤ u.card^2 := by
  calc
    _ ≤ ∑ v ∈ inside V u, u.card*v.card := Finset.sum_le_sum fun v hv => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.mem_filter.mp hv).2)
    _ ≤ _ := by
      rw [← Finset.mul_sum,pow_two]
      exact Nat.mul_le_mul_left _ (h.inside_le _)

theorem Fits.sum (h : Fits V U) (hs : Separate U) (hv : Separate V)
    (f : Finset X → ℕ) : (∑ v ∈ V, f v) = ∑ u ∈ U, ∑ v ∈ inside V u, f v := by
  have hd : (↑U : Set (Finset X)).PairwiseDisjoint (inside V) := by
    intro u hu w hw hn
    apply Finset.disjoint_left.mpr
    intro v hu' hw'
    obtain ⟨x,hx⟩ := hv.nonempty _ (Finset.mem_filter.mp hu').1
    exact Finset.disjoint_left.mp (hs.disjoint hu hw hn)
      ((Finset.mem_filter.mp hu').2 hx) ((Finset.mem_filter.mp hw').2 hx)
  have he : U.biUnion (inside V) = V := by
    ext v
    rw [Finset.mem_biUnion]
    constructor
    · exact fun ⟨_,_,hv⟩ => (Finset.mem_filter.mp hv).1
    intro hv
    obtain ⟨u,hu,hle⟩ := h v hv
    exact ⟨u,hu,Finset.mem_filter.mpr ⟨hv,hle⟩⟩
  rw [← Finset.sum_biUnion hd,he]

theorem Fits.sum_wide (h : Fits V U) (hs : Separate U) (hv : Separate V) :
    (∑ v ∈ V, wide v.card) ≤ ∑ u ∈ U, wide u.card := by
  rw [h.sum hs hv (fun u => wide u.card)]
  exact Finset.sum_le_sum fun u _ => hv.inside_wide u

theorem Fits.sum_square (h : Fits V U) (hs : Separate U) (hv : Separate V) :
    (∑ v ∈ V, v.card^2) ≤ ∑ u ∈ U, u.card^2 := by
  rw [h.sum hs hv (fun u => u.card^2)]
  exact Finset.sum_le_sum fun u _ => hv.inside_square u

theorem selected {I : Type*} [DecidableEq I] {A U : Finset I} (ha : A ⊆ U)
    (f g l r : I → ℕ) (hle : ∀ u ∈ U, g u ≤ f u)
    (h : ∀ u ∈ A, g u + l u ≤ f u + r u) :
    (∑ u ∈ U, g u) + (∑ u ∈ A, l u) ≤ (∑ u ∈ U, f u) + ∑ u ∈ A, r u := by
  have h1 := Finset.sum_le_sum (s := A) h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h1
  have h2 := Finset.sum_le_sum (s := U \ A) (fun u hu => hle u (Finset.mem_sdiff.mp hu).1)
  rw [← Finset.sum_sdiff ha,← Finset.sum_sdiff ha (f := f)]
  omega

end GI.Auxiliary.SingleExponential.Forest
