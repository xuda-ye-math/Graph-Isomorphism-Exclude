module

public import GITheory.Auxiliary.Normalization.Frame

@[expose] public section

/-!
# Local replacements and their cumulative branching factor

The cost certificate uses the actual relative index in the initial
permutation representation. A deleted diagonal coordinate can use
the surviving cells in its faithfulness proof.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

structure Branch (f : Frame π s) where
  next : Frame π s
  sub : next.K ≤ f.K
  strict : next.budget < f.budget
  charge : next.K.relIndex f.K * 2^next.budget ≤ 2^f.budget

structure Focus (f : Frame π s) where
  cell : Cell X
  keep : List (Cell X)
  perm : f.cells.Perm (cell :: keep)

namespace Focus

variable {f : Frame π s} (u : Focus f)

theorem valid : u.cell.Valid π s f.K :=
  f.valid _ (u.perm.mem_iff.mpr List.mem_cons_self)

theorem size : u.cell.size ≤ s := by
  have h := f.width
  unfold volume at h
  rw [(u.perm.map _).sum_eq,List.map_cons,List.sum_cons] at h
  omega

theorem kept (c : Cell X) (hc : c ∈ u.keep) : c.Valid π s f.K :=
  f.valid _ (u.perm.mem_iff.mpr (List.mem_cons_of_mem _ hc))

def change (L : Subgroup G) (hl : L ≤ f.K) (l : List (Cell X))
    (hv : ∀ c ∈ l, c.Valid π s L) (hw : volume l ≤ u.cell.size)
    (hf : ∀ g ∈ L, (∀ c ∈ u.keep, c.Fixed π g) → (∀ c ∈ l, c.Fixed π g) →
      u.cell.Fixed π g) (k : ℕ) (hk : L.relIndex f.K ≤ 2^k)
    (hp : k + score s l ≤ u.cell.cost s) (hd : score s l < u.cell.cost s) : Branch f := by
  have hc : f.budget = u.cell.cost s + score s u.keep := by
    unfold Frame.budget score
    rw [(u.perm.map _).sum_eq,List.map_cons,List.sum_cons]
  let next : Frame π s := {
    K := L
    cells := l ++ u.keep
    valid := by
      intro c h
      exact (List.mem_append.mp h).elim (hv c) (fun t => (u.kept c t).restrict hl)
    width := by
      have h := f.width
      unfold volume at h hw ⊢
      rw [(u.perm.map _).sum_eq,List.map_cons,List.sum_cons] at h
      rw [List.map_append,List.sum_append]
      exact (Nat.add_le_add_right hw _).trans h
    faithful := by
      intro g hg h
      apply f.faithful g (hl hg)
      intro c hmem
      have hkeep : ∀ c ∈ u.keep, c.Fixed π g :=
        fun d hd => h d (List.mem_append_right _ hd)
      rcases List.mem_cons.mp (u.perm.mem_iff.mp hmem) with he|he
      · rw [he]
        exact hf g hg hkeep fun d hd => h d (List.mem_append_left _ hd)
      · exact hkeep c he }
  have hn : next.budget = score s l + score s u.keep := by
    change score s (l ++ u.keep) = _
    simp only [score,List.map_append,List.sum_append]
  refine ⟨next,hl,by omega,?_⟩
  change L.relIndex f.K * 2^next.budget ≤ _
  refine (Nat.mul_le_mul_right _ hk).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Focus

end GI.Auxiliary.Normalization
