module

public import GITheory.Auxiliary.SingleExponential.Forest.Step
public import GIReduce.Auxiliary.SingleExponential.Recursion.Split

@[expose] public section

/-!
# Retained forests as the history for exact comparison

Every supplied cut keeps the concrete laminar tree. A charged subgroup
in permutation coordinates pulls back to the given faithful group with
the same relative index. The membership test drives the bounded Schreier
search in the original group.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv Recursion

noncomputable def history : History 242 where
  State q := Tree q.X
  valid q K T := K.map q.π ≤ T.aut
  start q := Tree.star q.X
  init _ := by rw [Tree.aut_star]; exact le_top
  bank q K T := T.bank (K.map q.π)
  bound _ _ _ _ := Tree.cap _ _
  cut _ _ _ T ha h :=
    ⟨(Subgroup.map_mono h).trans ha,(Tree.Refines.cut T (Subgroup.map_mono h)).mono⟩

variable {q : Instance} (x : Frame history q)

abbrev tree : Tree q.X := x.forest

abbrev group := x.K.map q.π

theorem pull {L : Subgroup (Perm q.X)} (h : L ≤ group x) : (L.comap q.π).map q.π = L := by
  rw [Subgroup.map_comap_eq]
  exact inf_eq_right.mpr (h.trans (Subgroup.map_le_range _ _))

def split (U : Tree q.X) (L : Subgroup (Perm q.X)) (h : L < group x)
    (step : (tree x).Step (group x) U L)
    (test : x.K → Bool) (mem : ∀ g, test g = true ↔ q.π g.val ∈ L) :
    Split x where
  L := L.comap q.π
  proper := (Subgroup.map_lt_map_iff_of_injective q.D.inj).mp (by
    rw [pull x h.le]
    exact h)
  forest := U
  valid := by
    change (L.comap q.π).map q.π ≤ U.aut
    rw [pull x h.le]
    exact step.valid
  charge := by
    change (L.comap q.π).relIndex x.K * 2 ^ U.bank ((L.comap q.π).map q.π) ≤
      2 ^ (tree x).bank (group x)
    rw [Subgroup.relIndex_comap,pull x h.le]
    exact step.charge
  test := test
  mem := mem

end GI.Auxiliary.SingleExponential.Forest
