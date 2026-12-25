module

public import GIReduce.Auxiliary.SingleExponential.Forest.Select
public import GITheory.Auxiliary.SingleExponential.Forest.Half

@[expose] public section

/-!
# The ordered half of an oversized class

Use the first half of the reference children. The transported halves
are patches at every member. The subgroup test only uses the original
union of reference children.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion

namespace Half

variable {q : Instance} {x : Frame history q} (u : Top x)

abbrev length := (TreeOrder.children q (tree x) u.val).length / 2

def atIndex (j : Fin (length u)) : (tree x).children u.val :=
  (TreeOrder.labels q (tree x) u.val).symm (Fin.castLE (Nat.div_le_self _ _) j)

def list := List.ofFn (atIndex u)

def set := (list u).toFinset

theorem size : (set u).card = ((tree x).children u.val).card / 2 := by
  have h : (list u).Nodup := List.nodup_ofFn.mpr
    ((TreeOrder.labels q (tree x) u.val).symm.injective.comp (Fin.castLE_injective _))
  rw [set,List.toFinset_card_of_nodup h,list,List.length_ofFn,length,TreeOrder.arity]

variable (R : Crown x)

abbrev change := R.halveTree u (set u) (size u)

def cut (h : ¬Small R u) : Split x :=
  paid x (change u R).result (R.halve u (set u)) (R.proper u _ (size u))
    (R.halve_step u _ (size u) (le_of_not_ge h)).1

theorem mem_cut (h : ¬Small R u) (g : x.K) :
    g.val ∈ (cut u R h).L ↔
      regions q.X (q.π g.val) (Tree.join (set u)) = Tree.join (set u) :=
  R.halve_iff u _ (actionEquiv x g)

theorem other (v : R.members u) :
    v.val \ R.side u v (set u) = R.side u v (set u)ᶜ := by
  have e := R.side_cover u v (set u)
  have d := R.side_apart u v (set u)
  exact (show v.val \ R.side u v (set u) =
      (R.side u v (set u) ∪ R.side u v (set u)ᶜ) \ R.side u v (set u) by rw [e]).trans
    (by rw [Finset.union_sdiff_left,Finset.sdiff_eq_self_iff_disjoint.mpr d.symm])

end Half
end GI.Auxiliary.SingleExponential.Forest
