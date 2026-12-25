module

public import GITheory.Auxiliary.Normalization.Dye

@[expose] public section

/-!
# Compression by a transverse coloring

Keeping one column is faithful on the whole cell after restricting
to the color stabilizer. The kernel of projection to the surviving
letters is therefore unchanged.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X Y : Type} [Group G] [DecidableEq X] [Fintype Y]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s} {u : Focus f}

namespace Grid

variable (A : Grid u Y)

def color (x : u.cell.points) := (A.read x).2

def preserve : Subgroup f.K := (dye u.action A.cols).stabilizer A.color

theorem column_valid (j : Fin A.cols) :
    (A.column j).Valid π s (A.preserve.map f.K.subtype) := by
  have h₁ := A.rows_ge
  have h₂ := A.rows_le
  refine ⟨by rw [A.column_size]; omega,?_,?_,by simp [column]⟩
  · rw [A.column_size]
    exact (show Fintype.card Y ≤ u.cell.size by omega).trans u.valid.cap
  · apply stable_of_read _ (A.column_subset j)
    intro g hg x
    rw [A.in_column, A.in_column]
    exact iff_of_eq (congrArg (· = j) ((mem_dye _ _ _).mp hg x))

theorem column_fixed (j : Fin A.cols) (g : f.K) (hg : g ∈ A.preserve)
    (h : (A.column j).Fixed π g.val) : u.cell.Fixed π g.val := by
  have he (y : Y) : A.blocks g y = y := by
    let x := A.point y j
    have hx : x.val ∈ (A.column j).points := (A.in_column x j).mpr (by
      rw [show A.read x = _ from A.read_point y j])
    have hf : u.action g x = x := Subtype.ext (h _ hx)
    have hp := A.project g x
    rw [hf,show A.read x = _ from A.read_point y j] at hp
    exact hp.symm
  intro x hx
  let z : u.cell.points := ⟨x,hx⟩
  have hz : u.action g z = z := A.read.injective (Prod.ext
    ((A.project g z).trans (he _)) ((mem_dye _ _ _).mp hg z))
  exact congrArg Subtype.val hz

def shrink (hc : A.cols < threshold s) : Branch f := by
  let j : Fin A.cols := ⟨0,lt_of_lt_of_le (by decide) A.cols_ge⟩
  have h₁ := A.rows_ge
  have h₂ := A.rows_le
  have hi : (A.preserve.map f.K.subtype).relIndex f.K ≤ 2^(bits s*u.cell.size) := by
    rw [mapped_index]
    simpa only [Fintype.card_coe,Cell.size,preserve] using dye_index u.action hc.le A.color
  have hcost : bits s*u.cell.size + score s [A.column j] + 1 ≤ u.cell.cost s := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,Cell.cost,A.column_size]
    exact compress _ _ (by omega) A.rows_le (A.column j).pending_le
  refine u.change _ (Subgroup.map_subtype_le A.preserve) [A.column j]
    (by simpa using A.column_valid j) ?_ ?_ _ hi (by omega) (by omega)
  · simp only [volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,A.column_size]
    omega
  · rintro _ ⟨g,hg,rfl⟩ _ h
    exact A.column_fixed j g hg (h _ List.mem_cons_self)

end Grid

end GI.Auxiliary.Normalization
