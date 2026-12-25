module

public import GIReduce.Bound.Height.Factors.Product

@[expose] public section

/-!
# Computing a lift with prescribed support

Start with the derived subgroup of the cover and impose all simple
kernels except one. The remaining projection is onto by independence.
Paired sifting recovers a lift of any desired value with every other
simple coordinate trivial.
-/

namespace GI.Height.Compute.Enumeration

open Service Function Subgroup

variable {G H X : Type} [Group G] [Group H] {π : G →* H} {n : ℕ}
    (e : Enumeration π n) [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) (i : e.Index)

def others := ((List.finRange e.maps.length).filter (· != i)).map e.item

def singleList :=
  intersect D (NormalList.derived D.ρ D.points s 1) (e.others i)

theorem single_length : (e.singleList D s i).length ≤ Fintype.card X ^ 2 :=
  intersect_short _ _ _

include hs in
theorem single_iff (g : G) :
    g ∈ listGroup (e.singleList D s i) ↔
      g ∈ commutator G ∧ ∀ j : e.Index, j ≠ i → e.p j g = 1 := by
  rw [singleList,intersect_iff,NormalList.derived_correct _ _ _ D.faithful D.covers hs,
    Subgroup.derivedSeries_one,others,List.forall_mem_map]
  simp only [List.mem_filter,List.mem_finRange,true_and,bne_iff_ne]

abbrev singleGroup := listGroup (e.singleList D s i)

def singleMap : e.singleGroup D s i →* e.target i :=
  (e.p i).comp (e.singleGroup D s i).subtype

include hs in
theorem single_onto : Surjective (e.singleMap D s i) := by
  intro t
  obtain ⟨x,hx,he⟩ := e.derived_lift (Pi.mulSingle i t)
  have hm : x ∈ e.singleGroup D s i :=
    (e.single_iff D s hs i x).mpr ⟨hx,fun j hj =>
      (he j).trans (Pi.mulSingle_eq_of_ne hj t)⟩
  exact ⟨⟨x,hm⟩,(he i).trans (Pi.mulSingle_eq_same _ _)⟩

def representative (t : e.target i) :=
  (D.restrict (e.singleGroup D s i)).lift (e.item i).domain (e.singleMap D s i)
    (fullList _ (e.singleList D s i) rfl) t

def lift (t : e.target i) := (e.representative D s i t).val

include hs

theorem lift_derived (t : e.target i) : e.lift D s i t ∈ commutator G :=
  ((e.single_iff D s hs i _).mp (e.representative D s i t).property).1

theorem lift_here (t : e.target i) : e.p i (e.lift D s i t) = t :=
  Domain.lift_eq _ _ _ _ (fullList_eq _ _ _) (e.single_onto D s hs i) t

theorem lift_away (t : e.target i) (j : e.Index) (hj : j ≠ i) :
    e.p j (e.lift D s i t) = 1 :=
  ((e.single_iff D s hs i _).mp (e.representative D s i t).property).2 j hj

theorem lift_value (t : e.target i) :
    e.joint (e.lift D s i t) = Pi.mulSingle i t := by
  funext j
  by_cases h : j = i
  · subst j
    exact (e.lift_here D s hs i t).trans (Pi.mulSingle_eq_same i t).symm
  exact (e.lift_away D s hs i t j h).trans (Pi.mulSingle_eq_of_ne h t).symm

end GI.Height.Compute.Enumeration

