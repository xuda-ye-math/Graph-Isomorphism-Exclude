module

public import GIReduce.Graph.Controller.Numbering
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Numbering a masked domain

All indices in these sums start at zero. The mask can have gaps, and an
empty mask gives an empty domain. A forward lookup counts the selected
positions before the specified label. Inverse lookup uses a bounded sum
with exactly one selected term on each valid input.
-/

namespace GI.Graph.Rooted

structure Domain where
  bound : ℕ
  mask : ℕ → ℕ

namespace Domain

def rank (D : Domain) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if D.mask j = 1 then 1 else 0

def size (D : Domain) : ℕ := D.rank D.bound

def select (D : Domain) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range D.bound,
    if D.mask j = 1 then (if D.rank j = r then j else 0) else 0

variable {D : Domain} {i j : ℕ}

theorem rank_mono (D : Domain) : Monotone D.rank := by
  intro i j h
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem rank_lt (hi : D.mask i = 1) (hij : i < j) : D.rank i < D.rank j := by
  have e : D.rank (i+1) = D.rank i + 1 := by
    rw [rank, rank, Finset.sum_range_succ, ite_eq_left hi]
  exact Nat.lt_of_succ_le (e ▸ D.rank_mono hij : D.rank i + 1 ≤ D.rank j)

theorem rank_inj (hi : D.mask i = 1) (hj : D.mask j = 1) (h : D.rank i = D.rank j) :
    i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((rank_lt hi lt).ne h).elim
  · exact eq
  · exact ((rank_lt hj gt).ne h.symm).elim

theorem select_rank (hi : D.mask i = 1) (h : i < D.bound) :
    D.select (D.rank i) = i := by
  unfold select
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h)]
  · simp [hi]
  · intro j _ ne
    by_cases hj : D.mask j = 1
    · simp [hj, show D.rank j ≠ D.rank i from fun e => ne (rank_inj hj hi e)]
    · simp [hj]

/-- A mask enumerates exactly the labels of the abstract carrier. -/
structure Shows {X : Type} (D : Domain) (label : X → ℕ) : Prop where
  inj : Function.Injective label
  lt : ∀ x, label x < D.bound
  mem : ∀ i, i < D.bound → (D.mask i = 1 ↔ ∃ x, label x = i)

namespace Shows

variable {X : Type} {label : X → ℕ} (h : D.Shows label)

include h

theorem marked (x : X) : D.mask (label x) = 1 :=
  (h.mem _ (h.lt x)).mpr ⟨x,rfl⟩

theorem size_eq : D.size = Nat.card X := by
  let S := (Finset.range D.bound).filter (fun i => D.mask i = 1)
  have eq : (S : Set ℕ) = Set.range label := by
    ext i
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun t => (h.mem i t.1).mp t.2, by rintro ⟨x,rfl⟩; exact ⟨h.lt x,h.marked x⟩⟩
  have hc : S.card = Nat.card X := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, eq, Nat.card_range_of_injective h.inj]
  simpa only [S, Finset.card_filter, size, rank] using hc

noncomputable def index : X ≃ Fin (Nat.card X) :=
  Equiv.ofBijective (fun x => ⟨D.rank (label x),
    by rw [← h.size_eq]; exact rank_lt (h.marked x) (h.lt x)⟩)
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun x y e => h.inj (rank_inj (h.marked x) (h.marked y) (congrArg Fin.val e)),
        (Nat.card_fin _).symm⟩)

theorem index_val (x : X) : (h.index x).val = D.rank (label x) := rfl

theorem select_index (x : X) : D.select (h.index x).val = label x :=
  select_rank (h.marked x) (h.lt x)

theorem select_eq (i : Fin (Nat.card X)) : D.select i.val = label (h.index.symm i) := by
  simpa only [Equiv.apply_symm_apply] using h.select_index (h.index.symm i)

end Shows
end Domain

end GI.Graph.Rooted
