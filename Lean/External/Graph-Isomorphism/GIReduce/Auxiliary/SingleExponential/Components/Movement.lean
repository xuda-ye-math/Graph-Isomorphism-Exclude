module

public import GITheory.Auxiliary.SingleExponential.Components.Movement
public import GIReduce.Algebra.Finite.Affine.Add

@[expose] public section

/-!
# The movement list and source stabilizer of a rectangle

Both lists use the given ordered generators, without a group
enumeration. The representative is the first one in the orbit scan.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W]

namespace Orbit

open GI.FiniteAlgebra.Transport

variable {P R : Family F G W} (o : Orbit P R) (l : List G) (hl : listGroup l = ⊤)
    (i j : o.Index)

def seek : Option G :=
  (Sift.orbitReps o.action i l).find? fun g => decide (o.action.act i g = j)

include hl in
theorem found : (o.seek l i j).isSome := by
  unfold seek
  cases h : (Sift.orbitReps o.action i l).find? (fun g => decide (o.action.act i g = j)) with
  | some => rfl
  | none =>
    obtain ⟨g,hg⟩ := o.trans i j
    obtain ⟨a,ha,he⟩ := Sift.orbitReps_complete o.action i l
      (show g ∈ listGroup l from hl.symm ▸ Subgroup.mem_top g)
    exact False.elim (List.find?_eq_none.mp h a ha (decide_eq_true (he.trans hg)))

def representative : G := (o.seek l i j).get (o.found l hl i j)

theorem seek_eq : o.seek l i j = some (o.representative l hl i j) :=
  (Option.some_get _).symm

theorem moves : o.action.act i (o.representative l hl i j) = j :=
  of_decide_eq_true (List.find?_some (p := fun g => decide (o.action.act i g = j))
    (o.seek_eq l hl i j))

def move : o.Movement i j :=
  ⟨_,o.moves l hl i j,_,_,P.base _,R.base _⟩

include hl in
theorem stabilizer :
    listGroup (Sift.stabilizerList o.action i l) = o.K i := by
  rw [Sift.stabilizerList_correct,hl,top_inf_eq]

def gens : List (o.K i) := asMembers (o.K i) _ (o.stabilizer l hl i)

theorem gens_top : listGroup (o.gens l hl i) = ⊤ := asMembers_generated _ _ _

theorem gens_map : (o.gens l hl i).map (o.K i).subtype = Sift.stabilizerList o.action i l := by
  rw [gens,asMembers,List.map_map]
  exact (List.attach_map_val (l := Sift.stabilizerList o.action i l) (f := id)).trans (List.map_id _)

theorem gens_length : (o.gens l hl i).length ≤ o.count * (2 * l.length) := by
  rw [← List.length_map (f := (o.K i).subtype),o.gens_map]
  simpa only [Fintype.card_fin] using Sift.stabilizerList_length o.action i l

end Orbit
end GI.Auxiliary.SingleExponential.Components
