module

public import GITheory.Auxiliary.Normalization.Grid

@[expose] public section

/-!
# Large blocks

One branch is needed per element of the induced permutation image on
rows. Its kernel can read the rows as separate active cells.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X Y : Type} [Group G] [DecidableEq X] [Fintype Y]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s} {u : Focus f}

namespace Grid

variable (A : Grid u Y)

theorem row_valid (y : Y) :
    (A.row y).Valid π s (A.blocks.ker.map f.K.subtype) := by
  have h₁ := A.cols_ge
  have h₂ := A.rows_ge
  refine ⟨by rw [A.row_size]; omega,?_,?_,by simp [row]⟩
  · rw [A.row_size]
    exact (show A.cols ≤ u.cell.size by
      rw [A.total]
      exact Nat.le_mul_of_pos_left _ (by omega)).trans u.valid.cap
  · apply stable_of_read _ (A.row_subset y)
    intro g hg x
    rw [A.in_row, A.in_row, A.project,MonoidHom.mem_ker.mp hg, Perm.one_apply]

theorem row_volume (ys : List Y) : volume (ys.map A.row) = ys.length * A.cols := by
  induction ys with
  | nil => simp [volume]
  | cons y ys ih =>
    change (A.row y).size + volume (ys.map A.row) = _
    rw [A.row_size,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem row_cost (ys : List Y) : score s (ys.map A.row) = ys.length * price s A.cols 1 := by
  induction ys with
  | nil => simp [score]
  | cons y ys ih =>
    change (A.row y).cost s + score s (ys.map A.row) = _
    rw [Cell.cost,A.row_size,ih,List.length_cons,Nat.succ_mul,add_comm]
    rfl

def split (ys : List Y) (hlen : ys.length = Fintype.card Y) (hy : ∀ y, y ∈ ys)
    (hc : threshold s ≤ A.cols) : Branch f := by
  have h₀ := A.rows_le
  have h₁ := u.size
  have hi : (A.blocks.ker.map f.K.subtype).relIndex f.K ≤ 2^(threshold s * Fintype.card Y) := by
    refine (image_bound A.blocks).trans ?_
    rw [Nat.card_perm,Nat.card_eq_fintype_card]
    exact block_bound (by omega)
  have hcost : threshold s * Fintype.card Y + score s (ys.map A.row) + 1 ≤ u.cell.cost s := by
    rw [A.row_cost,hlen,Cell.cost,A.total]
    exact large _ _ A.rows_ge hc
  refine u.change _ (Subgroup.map_subtype_le A.blocks.ker) (ys.map A.row)
    ?_ ?_ ?_ _ hi (by omega) (by omega)
  · intro c hc
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
    exact A.row_valid y
  · rw [A.row_volume,hlen,A.total]
  · intro g _ _ h x hx
    let y := (A.read ⟨x,hx⟩).1
    exact h (A.row y) (List.mem_map_of_mem (hy y)) x ((A.in_row ⟨x,hx⟩ y).mpr rfl)

end Grid

end GI.Auxiliary.Normalization
