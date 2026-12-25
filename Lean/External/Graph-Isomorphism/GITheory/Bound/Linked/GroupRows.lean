module

public import GITheory.Bound.Linked.Component
public import GITheory.Bound.Linked.Advance

@[expose] public section

/-!
# Independence between entire components

Split a top-kernel element on the set of all parts touching one
component. No such part touches any other component. Within a
component the lifts may be correlated across any number of rows.
-/

namespace GI.Faithful.Linked

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I] [LinearOrder I]
    {S : System G Q I X} {A : Parts S.rows P} {a : X → C}

theorem Linkage.grouped_independent (L : Linkage (S := S) A a) :
    (A.grouped S).Independent := by
  intro i g hg
  by_cases hi : A.head i = i
  · obtain ⟨h,ht,hs,hq⟩ := L.split_set (A.touch (A.component i)) g hg
    refine ⟨h,⟨ht,?_⟩,?_⟩
    · rintro x ⟨_,hne,j,rfl,hx⟩
      refine (L.trivial j h ht).mp ?_ x hx
      intro p hp
      apply hq
      intro he
      exact hne (((A.head_eq _ _).mpr ((A.connected _ _).mpr
        ((A.component_touch hp).mp he))).symm.trans hi)
    rintro x ⟨j,he,hx⟩
    exact L.agree j hg ht (fun p hp => hs p ((A.component_touch hp).mpr
      ((A.connected _ _).mp ((A.head_eq _ _).mp (hi.trans he.symm))))) x hx
  refine ⟨1,((A.grouped S).supported i).one_mem,?_⟩
  rintro _ ⟨j,rfl,_⟩
  exact (hi (A.head_head j)).elim

namespace Parts

variable (S : System G Q I X) (A : Parts S.rows P) (i j : I) (a b : X → C)

def branch (v : I) : Set G := {g | S.labels.act i g = v ∧
  ∀ x ∈ A.component i, S.holds a b x g}

theorem grouped_live (hi : A.head i = i) (g : G) :
    g ∈ (A.grouped S).entry a b i j ↔
      ∃ v, A.head v = j ∧ g ∈ A.branch S i a b v := by
  have he : A.pushed.act i (S.top g) = A.head (S.labels.act i g) := by
    exact (congrArg (fun k => A.pushed.act k (S.top g)) hi.symm).trans (A.pushed_head _ _)
  constructor
  · rintro ⟨hj,h⟩
    refine ⟨_,he.symm.trans hj,rfl,?_⟩
    intro k hk x hx
    exact h x ⟨k,((A.head_eq i k).mpr ((A.connected _ _).mpr hk)).symm.trans hi,hx⟩
  rintro ⟨_,hj,rfl,h⟩
  refine ⟨he.trans hj,?_⟩
  rintro x ⟨k,hk,hx⟩
  exact h k ((A.connected i k).mp ((A.head_eq _ _).mp (hi.trans hk.symm))) x hx

theorem grouped_dummy (hi : A.head i ≠ i) (g : G) :
    g ∈ (A.grouped S).entry a b i j ↔ i = j := by
  constructor
  · exact fun h => (A.pushed_dummy hi _).symm.trans h.1
  rintro rfl
  refine ⟨A.pushed_dummy hi _,?_⟩
  rintro _ ⟨k,rfl,_⟩
  exact (hi (A.head_head k)).elim

theorem grouped_closed : TernaryClosed ((A.grouped S).entry a b i j) :=
  fun _ _ _ hg hh hk => (A.grouped S).rectangle a b hg hh hk

end Parts
end GI.Faithful.Linked
