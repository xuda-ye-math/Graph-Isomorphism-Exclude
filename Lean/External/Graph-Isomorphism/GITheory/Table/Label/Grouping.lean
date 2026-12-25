module

public import GITheory.Table.Label.Classes

@[expose] public section

/-!
# Two recursive matches for an intransitive split

First match each pair of fibers under the original labels, retaining the
entire solution coset. Match this table under the coarser labels. Both
directions of coverage follow from transport of the coset relation by
the same element, including in the presence of empty entries.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H] {M : Subgroup H}
    (L : Side H I) (R : Side H J) (T : I → J → Set H)
    (N : Subgroup H) [DecidablePred (· ∈ N)]

def grouped (i : I) (j : J) := Match (L.fiber N i) (R.fiber N j) T

theorem grouped_rectangle (h : Rectangle T) : Rectangle (grouped L R T N) :=
  fun _ _ _ _ _ _ _ hg hh hk => match_rectangle T h hg hh hk

theorem fiber_moves (hm : Moves L R T M) (i : I) (j : J) :
    Moves (L.fiber N i) (R.fiber N j) T M :=
  fun _ _ _ ha hb => hm (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1

variable (hn : M ≤ N) (hm : Moves L R T M)

include hn hm

theorem grouped_moves : Moves (L.groups N) (R.groups N) (grouped L R T N) N := by
  intro i j g hi _ hg
  have hi' := (L.groups_sub N).subset hi
  obtain ⟨b,hb,he⟩ := hg.1 i (L.in_fiber N hi')
  obtain ⟨hb',hf⟩ := (R.fiber_iff N j b).mp hb
  exact ((hm hi' hb' he).mono hn).trans hf.symm

theorem fiber_match {g : H} (hg : g ∈ Match L R T)
    {i : I} {j : J} (he : Same N (L.label i * g) (R.label j)) :
    g ∈ grouped L R T N i j := by
  constructor
  · intro a ha
    obtain ⟨ha',hf⟩ := (L.fiber_iff N i a).mp ha
    obtain ⟨b,hb,hab⟩ := hg.1 a ha'
    have hb' := (he.transport ((hm ha' hb hab).mono hn)).mp hf
    exact ⟨b,(R.fiber_iff N j b).mpr ⟨hb,hb'⟩,hab⟩
  · intro b hb
    obtain ⟨hb',hf⟩ := (R.fiber_iff N j b).mp hb
    obtain ⟨a,ha,hab⟩ := hg.2 b hb'
    have ha' := (he.transport ((hm ha hb' hab).mono hn)).mpr hf
    exact ⟨a,(L.fiber_iff N i a).mpr ⟨ha,ha'⟩,hab⟩

theorem grouping :
    Match (L.groups N) (R.groups N) (grouped L R T N) = Match L R T := by
  ext g
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨a,ha,hi'⟩ := L.group_of N hi
      obtain ⟨b,_,he⟩ := h.1 a ha
      obtain ⟨j,hj,hij⟩ := he.1 i hi'
      exact ⟨j,(List.mem_filter.mp hj).1,hij⟩
    · intro j hj
      obtain ⟨b,hb,hj'⟩ := R.group_of N hj
      obtain ⟨a,_,he⟩ := h.2 b hb
      obtain ⟨i,hi,hij⟩ := he.2 j hj'
      exact ⟨i,(List.mem_filter.mp hi).1,hij⟩
  intro h
  constructor
  · intro i hi
    have hi' := (L.groups_sub N).subset hi
    obtain ⟨j,hj,hij⟩ := h.1 i hi'
    obtain ⟨b,hb,hj'⟩ := R.group_of N hj
    have he := ((hm hi' hj hij).mono hn).trans ((R.fiber_iff N b j).mp hj').2.symm
    exact ⟨b,hb,fiber_match L R T N hn hm h he⟩
  · intro j hj
    have hj' := (R.groups_sub N).subset hj
    obtain ⟨i,hi,hij⟩ := h.2 j hj'
    obtain ⟨a,ha,hi'⟩ := L.group_of N hi
    have he := (((L.fiber_iff N a i).mp hi').2.post g).trans ((hm hi hj' hij).mono hn)
    exact ⟨a,ha,fiber_match L R T N hn hm h he⟩

end GI.Tables.Label
