module

public import GITheory.Auxiliary.Normalization.Divide

@[expose] public section

/-!
# Uniform blocks in a transitive cell

Positions are read as a row (a block) and a column (a color).
Only the row coordinate is assumed equivariant.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X Y : Type} [Group G] [DecidableEq X] [Fintype Y]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s} {u : Focus f}

structure Grid (u : Focus f) (Y : Type) [Fintype Y] where
  cols : ℕ
  read : ↥u.cell.points ≃ Y × Fin cols
  blocks : f.K →* Perm Y
  project : ∀ g x, (read (u.action g x)).1 = blocks g (read x).1
  rows_ge : 2 ≤ Fintype.card Y
  cols_ge : 2 ≤ cols

theorem stable_of_read {N : Subgroup f.K} (d : Cell X) (hs : d.points ⊆ u.cell.points)
    (h : ∀ g ∈ N, ∀ x : u.cell.points, (u.action g x).val ∈ d.points ↔ x.val ∈ d.points) :
    d.Stable π (N.map f.K.subtype) := by
  rintro _ ⟨g,hg,rfl⟩ x
  by_cases hx : x ∈ u.cell.points
  · exact h g hg ⟨x,hx⟩
  · have hn := (u.valid.stable _ g.property x).not.mpr hx
    exact iff_of_false (fun h' => hn (hs h')) (fun h' => hx (hs h'))

namespace Grid

variable (A : Grid u Y)

theorem total : u.cell.size = Fintype.card Y * A.cols := by
  simpa only [Fintype.card_coe, Fintype.card_prod,Fintype.card_fin,Cell.size] using
    Fintype.card_congr A.read

include A in
theorem rows_le : 2 * Fintype.card Y ≤ u.cell.size := by
  rw [A.total,mul_comm]
  exact Nat.mul_le_mul_left _ A.cols_ge

def point (y : Y) (j : Fin A.cols) := A.read.symm (y,j)

theorem read_point (y : Y) (j : Fin A.cols) : A.read (A.point y j) = (y,j) :=
  A.read.apply_symm_apply _

def row (y : Y) : Cell X where
  points := Finset.univ.map
    ⟨fun j => (A.point y j).val, fun _ _ h =>
      congrArg Prod.snd (A.read.symm.injective (Subtype.ext h))⟩
  pending := true

def column (j : Fin A.cols) : Cell X where
  points := Finset.univ.map
    ⟨fun y => (A.point y j).val, fun _ _ h =>
      congrArg Prod.fst (A.read.symm.injective (Subtype.ext h))⟩
  pending := true

theorem row_size (y : Y) : (A.row y).size = A.cols := by simp [Cell.size,row]

theorem column_size (j : Fin A.cols) : (A.column j).size = Fintype.card Y := by
  simp [Cell.size,column]

theorem in_row (x : u.cell.points) (y : Y) : x.val ∈ (A.row y).points ↔ (A.read x).1 = y := by
  rw [row,Finset.mem_map]
  constructor
  · rintro ⟨j,_,he⟩
    have hx : A.point y j = x := Subtype.ext he
    rw [← hx,A.read_point]
  · intro he
    refine ⟨(A.read x).2,Finset.mem_univ _,?_⟩
    change (A.read.symm (y,(A.read x).2)).val = _
    rw [← he,Prod.mk.eta,A.read.symm_apply_apply]

theorem in_column (x : u.cell.points) (j : Fin A.cols) :
    x.val ∈ (A.column j).points ↔ (A.read x).2 = j := by
  rw [column,Finset.mem_map]
  constructor
  · rintro ⟨y,_,he⟩
    have hx : A.point y j = x := Subtype.ext he
    rw [← hx,A.read_point]
  · intro he
    refine ⟨(A.read x).1,Finset.mem_univ _,?_⟩
    change (A.read.symm ((A.read x).1,j)).val = _
    rw [← he,Prod.mk.eta,A.read.symm_apply_apply]

theorem row_subset (y : Y) : (A.row y).points ⊆ u.cell.points := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
  exact (A.point y j).property

theorem column_subset (j : Fin A.cols) : (A.column j).points ⊆ u.cell.points := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact (A.point y j).property

end Grid

end GI.Auxiliary.Normalization
