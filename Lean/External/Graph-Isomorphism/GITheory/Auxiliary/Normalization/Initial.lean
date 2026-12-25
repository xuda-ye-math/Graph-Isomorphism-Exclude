module

public import GITheory.Auxiliary.Normalization.Dye
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# The only initial coloring

In the supplied order take consecutive cells of length at most the
width. Ignore empty cells. The construction includes the empty action.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

namespace Initial

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
  (π : G →* Perm X) (d : Domain X)

local notation "n" => Fintype.card X

theorem rank_lt (x : X) : d.points.idxOf x < n := by
  have he := d.inside_length Finset.univ
  simp [Domain.inside] at he
  rw [← he]
  exact List.idxOf_lt_length_iff.mpr (d.full x)

def color (x : X) : Fin (threshold n) :=
  ⟨d.points.idxOf x / width n,Nat.div_lt_of_lt_mul
    ((rank_lt d x).trans_le (by rw [mul_comm]; exact cover _))⟩

def cell (i : Fin (threshold n)) : Cell X :=
  ⟨Finset.univ.filter fun x => color d x = i,true⟩

theorem inside (i : Fin (threshold n)) (x : X) :
    x ∈ (cell d i).points ↔ color d x = i := by simp [cell]

theorem size (i : Fin (threshold n)) : (cell d i).size ≤ width n := by
  have hw (x : X) : 0 < width n := by
    have h := (rank_lt d x).trans_le (cover n)
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,mul_zero] at h
    exact Nat.not_lt_zero _ h
  refine le_trans (Finset.card_le_card_of_injOn (s := (cell d i).points)
    (t := Finset.range (width n)) (fun x => d.points.idxOf x % width n) ?_ ?_)
    (Finset.card_range _).le
  · exact fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (hw x))
  · intro x hx y hy e
    have he : d.points.idxOf x / width n = d.points.idxOf y / width n :=
      congrArg Fin.val (((inside d i x).mp hx).trans ((inside d i y).mp hy).symm)
    apply (List.idxOf_inj (d.full x)).mp
    have h := Nat.div_add_mod (d.points.idxOf x) (width n)
    dsimp only at e
    rw [he,e,Nat.div_add_mod] at h
    exact h.symm

def cells := ((List.finRange (threshold n)).map (cell d)).filter fun c => decide (0 < c.size)

theorem mass : volume (cells d) ≤ n := by
  unfold volume cells
  refine (List.Sublist.sum_le_sum (List.filter_sublist.map Cell.size)
    (fun _ _ => Nat.zero_le _)).trans ?_
  rw [List.map_map,← List.sum_toFinset _ (List.nodup_finRange _)]
  change (∑ i ∈ (List.finRange (threshold n)).toFinset,
    (Finset.univ.filter fun x => color d x = i).card) ≤ _
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (Finset.card_univ.le)

def frame (hπ : Function.Injective π) : Frame π n where
  K := (dye π (threshold n)).stabilizer (color d)
  cells := cells d
  valid := by
    intro c hc
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨of_decide_eq_true hp,size _ _,?_,by simp [cell]⟩
    intro g hg x
    rw [inside,inside,(mem_dye _ _ _).mp hg]
  width := mass d
  faithful := by
    intro g _ h
    apply hπ
    rw [map_one]
    apply Perm.ext
    intro x
    have hx := (inside d (color d x) x).mpr rfl
    apply h (cell d (color d x)) _ x hx
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange _),
      decide_eq_true (Finset.card_pos.mpr ⟨x,hx⟩)⟩

theorem index (hπ : Function.Injective π) :
    (frame π d hπ).K.index ≤ 2^(bits n*n) := dye_index π le_rfl (color d)

end Initial

end GI.Auxiliary.Normalization
