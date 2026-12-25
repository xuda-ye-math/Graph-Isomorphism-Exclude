module

public import GIReduce.Auxiliary.SingleExponential.Forest.Local
public import GITheory.Auxiliary.SingleExponential.Forest.Paired

@[expose] public section

/-!
# Ordering the classes and their domains

A family of masks is listed in input order and each entry carries its
membership certificate. This gives a common indexing convention for
the top tuple, a class, and the factors of the final comparison.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion Equiv

variable {q : Instance}

namespace Order

variable (q : Instance) (s : Finset (Finset q.X))

def list := (allMasks q).filter fun r => decide (r ∈ s)

theorem mem (r : Finset q.X) : r ∈ list q s ↔ r ∈ s := by
  simp only [list,List.mem_filter,mem_allMasks,true_and,decide_eq_true_eq]

theorem distinct : (list q s).Nodup :=
  (Tables.Subset.choices_nodup q.D.letters.distinct _).filter _

def order : Fin (list q s).length ≃ s where
  toFun i := ⟨(list q s).get i,(mem q s _).mp (List.get_mem _ _)⟩
  invFun v := ⟨_,List.idxOf_lt_length_of_mem ((mem q s _).mpr v.property)⟩
  left_inv i := Fin.ext (List.get_idxOf (distinct q s) i)
  right_inv v := Subtype.ext (List.idxOf_get (List.idxOf_lt_length_of_mem
    ((mem q s _).mpr v.property)))

def entries := List.ofFn (order q s)

theorem forget : (entries q s).map Subtype.val = list q s := by
  rw [entries,List.map_ofFn]
  exact List.ofFn_get _

theorem full (u : s) : u ∈ entries q s :=
  List.mem_ofFn.mpr ((order q s).surjective u)

end Order

abbrev Top (x : Frame history q) := (tree x).tops (group x)
abbrev Crown (x : Frame history q) := (tree x).Crown (group x)

theorem paired_iff (x : Frame history q) (a b : Finset q.X) :
    Tree.Crown.Paired (group x) a b ↔ TreeOrder.stabilizer x a = TreeOrder.stabilizer x b := by
  constructor
  · intro h
    ext g
    rw [TreeOrder.mem_stabilizer,TreeOrder.mem_stabilizer]
    exact and_congr_right fun hg => h (q.π g) ⟨g,hg,rfl⟩
  intro h
  rintro _ ⟨g,hg,rfl⟩
  change g ∈ x.K at hg
  have e := SetLike.ext_iff.mp h g
  rwa [TreeOrder.mem_stabilizer,TreeOrder.mem_stabilizer,and_iff_right hg,and_iff_right hg] at e

theorem member_iff {x : Frame history q} (R : Crown x) (u : Top x) (v : Finset q.X) :
    v ∈ R.members u ↔ v ∈ Top x ∧
      ∃ a ∈ TreeOrder.children q (tree x) u.val, ∃ b ∈ TreeOrder.children q (tree x) v,
        Tree.Crown.Paired (group x) a b := by
  simp only [TreeOrder.child]
  exact ⟨fun h => ⟨R.member_top u h,(R.same u ⟨v,R.member_top u h⟩).mp h⟩,
    fun h => (R.same u ⟨v,h.1⟩).mpr h.2⟩

end GI.Auxiliary.SingleExponential.Forest
