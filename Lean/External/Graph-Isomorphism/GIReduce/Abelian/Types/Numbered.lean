module

public import GIReduce.Abelian.Types.Labels
public import GITheory.Abelian.Types.Child

@[expose] public section

/-!
# Numbering and aligning the homogeneous columns

Each component is represented exactly once in the splitting list. The
index of a label stabilizer and the length of a search for an alignment
are bounded by the actual number of components.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)

theorem distinct : (roster N s hs hn).Nodup := by
  let _ := (data N s).decEq
  have := finite_center N s
  have := normalized_reduced (center_normalized N.action (listGroup s)) hs hn
  apply List.Nodup.of_map (fun b : Labels N s => toCenter b |>.val)
  rw [roster,List.map_map,labels,List.map_map]
  have he := (List.attach_map_val (l := projections (data N s)) (f := id)).trans
    (List.map_id _)
  exact he.symm ▸ projections_nodup (data N s)

abbrev Row := Fin (roster N s hs hn).length

def number : Labels N s ≃ Row N s hs hn := by
  let _ := labelEq N s
  exact {
    toFun a := ⟨_,List.idxOf_lt_length_of_mem (roster_full N s hs hn a)⟩
    invFun := (roster N s hs hn).get
    left_inv _ := List.idxOf_get _
    right_inv j := Fin.ext (List.get_idxOf (distinct N s hs hn) j) }

theorem count :
    Nat.card (Labels N s) = (roster N s hs hn).length := by
  rw [Nat.card_congr (number N s hs hn),Row,Nat.card_fin]

theorem count_pos : 0 < (roster N s hs hn).length := by
  have := N.dimension_pos_iff.mp hn
  have := finite_index N.action (listGroup s)
  have := nonempty N.action (listGroup s)
  rw [← count]
  exact Nat.card_pos

theorem row_mass (a : Labels N s) :
    (roster N s hs hn).length * degree a ≤ N.dimension := by
  rw [← count,N.dimension_eq]
  exact mass hs a

theorem count_le : (roster N s hs hn).length ≤ N.dimension := by
  have := N.dimension_pos_iff.mp hn
  obtain ⟨a⟩ := nonempty N.action (listGroup s)
  exact (Nat.le_mul_of_pos_right _ (degree_pos a)).trans (row_mass N s hs hn a)

def candidates (a : Labels N s) : List N.G := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact Sift.orbitReps (GI.Abelian.Types.action N.action (listGroup s)) a N.gens

theorem candidates_length (a : Labels N s) :
    (candidates N s hs hn a).length ≤ (roster N s hs hn).length := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  rw [← count,Nat.card_eq_fintype_card]
  exact Sift.orbitReps_length _ _ _

def align (a b : Labels N s) : N.G := by
  let _ := labelEq N s
  exact ((candidates N s hs hn a).find? fun g =>
    decide ((GI.Abelian.Types.action N.action (listGroup s)).act a g = b)).getD 1

theorem align_spec (a b : Labels N s) :
    (GI.Abelian.Types.action N.action (listGroup s)).act a (align N s hs hn a b) = b := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  let act := GI.Abelian.Types.action N.action (listGroup s)
  change act.act a (((candidates N s hs hn a).find? fun g =>
    decide (act.act a g = b)).getD 1) = b
  cases he : (candidates N s hs hn a).find? (fun g => decide (act.act a g = b)) with
  | none =>
    obtain ⟨g,hg⟩ := transitive (listGroup s) hs a b
    obtain ⟨u,hu,he'⟩ := Sift.orbitReps_complete act a N.gens
      (show g ∈ listGroup N.gens by rw [N.generated]; exact Subgroup.mem_top _)
    exact False.elim (List.find?_eq_none.mp he u hu (decide_eq_true (he'.trans hg)))
  | some g =>
    have h := List.find?_some he
    exact of_decide_eq_true h

end GI.Vector.Affine.Frame.Types
