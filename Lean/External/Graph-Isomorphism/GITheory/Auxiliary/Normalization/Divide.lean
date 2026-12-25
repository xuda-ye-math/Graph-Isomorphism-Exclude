module

public import GITheory.Auxiliary.Normalization.Eliminate

@[expose] public section

/-!
# Subdivision into two invariant cells

The subgroup remains unchanged. This operation strictly decreases
the budget even if both new cells will have to pay for their signs.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

namespace Focus

variable {f : Frame π s} (u : Focus f)

def divide (A : Finset X) (ha : A.Nonempty) (hi : A ⊂ u.cell.points)
    (ht : ∀ g ∈ f.K, ∀ x, π g x ∈ A ↔ x ∈ A) : Branch f := by
  let c : Cell X := ⟨A,true⟩
  let d : Cell X := ⟨u.cell.points \ A,true⟩
  have hp : c.size < u.cell.size := Finset.card_lt_card hi
  have he : c.size + d.size = u.cell.size := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hi.1
  have hc : c.Valid π s f.K :=
    ⟨Finset.card_pos.mpr ha,hp.le.trans u.valid.cap,ht,by simp [c]⟩
  have hd : d.Valid π s f.K := by
    refine ⟨by omega,le_trans (by omega) u.valid.cap,?_,?_⟩
    rotate_left
    · simp [d]
    intro g hg x
    simp only [d,Finset.mem_sdiff,u.valid.stable g hg,ht g hg]
  have h₀ : score s [c,d] < u.cell.cost s := by
    rw [score,List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,
      List.sum_nil,add_zero,Cell.cost,Cell.cost,Cell.cost,← he]
    exact subdivide _ _ hc.pos hd.pos c.pending_le d.pending_le
  apply u.change f.K le_rfl [c,d] _ _ _ 0 (by simp) (by simpa using h₀.le) h₀
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact hc
    · exact hd
  · simpa [volume] using he.le
  · intro g _ _ h x hx
    by_cases h' : x ∈ A
    · exact h c (by simp) x h'
    · exact h d (by simp) x (Finset.mem_sdiff.mpr ⟨hx,h'⟩)

end Focus

end GI.Auxiliary.Normalization
