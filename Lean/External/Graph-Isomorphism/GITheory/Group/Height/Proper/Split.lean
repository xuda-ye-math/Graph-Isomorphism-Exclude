module

public import GITheory.Group.Height.Proper.PairGenerators
public import GITheory.Group.Height.Proper.RootBound
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# Bounded generation for split exceptional groups

The simply laced models need four generators per vertex, with no
order estimate. In types G₂ and F₄ the general single-root estimate
already suffices because the dimensions are at most 52.
-/

namespace GI.Geck

variable {I M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ M N}
  {b : P.Base} [Fintype I] [P.IsReduced] (E : Type*) [Field E] [Finite E]

theorem SimplyLaced.generators (h : SimplyLaced b) :
    ∃ xs : List (group b E), listGroup xs = ⊤ ∧ xs.length = 4*b.support.card := by
  classical
  choose x y z w hs using fun i => long_pair_generators (h.long i) E
  let is := (Finset.univ : Finset b.support).toList
  let xs := is.map x ++ is.map y ++ is.map z ++ is.map w
  refine ⟨xs,?_,?_⟩
  · let L := (listGroup xs).map (group b E).subtype
    have ha (g : group b E) (hg : g ∈ xs) : g.val ∈ L :=
      ⟨g,Subgroup.subset_closure hg,rfl⟩
    have hl : group b E ≤ L := by
      apply (Subgroup.closure_le _).mpr
      rintro g ⟨i,a,rfl|rfl⟩
      · exact (hs i L (ha _ (by simp [xs,is])) (ha _ (by simp [xs,is]))
          (ha _ (by simp [xs,is])) (ha _ (by simp [xs,is])) a).1
      · exact (hs i L (ha _ (by simp [xs,is])) (ha _ (by simp [xs,is]))
          (ha _ (by simp [xs,is])) (ha _ (by simp [xs,is])) a).2
    apply top_unique
    intro g _
    obtain ⟨t,ht,he⟩ := hl g.property
    exact (Subtype.ext he : t = g) ▸ ht
  · simp [xs,is]
    omega

variable {E} {T : Type*} [Group T]

theorem SimplyLaced.image_generators (h : SimplyLaced b) (p : group b E →* T)
    (hp : Function.Surjective p) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length = 4*b.support.card := by
  obtain ⟨xs,hg,hl⟩ := h.generators E
  refine ⟨xs.map p,?_,by rw [List.length_map,hl]⟩
  rw [listGroup_map,hg,Subgroup.map_top_of_surjective _ hp]

theorem SplitType.alternatives (h : SplitType b) :
    b.support.card + Nat.card I ≤ 52 ∨ (SimplyLaced b ∧ b.support.card ≤ 8) := by
  rcases h with h|h|h|h|h
  · left; rw [h.rank]; have := h.card Code.g2; omega
  · left; rw [h.rank]; have := h.card Code.f4; omega
  · exact Or.inr ⟨h.laced (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      by rw [h.rank]; decide⟩
  · exact Or.inr ⟨h.laced (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      by rw [h.rank]; decide⟩
  · exact Or.inr ⟨h.laced (by intro i j; fin_cases i <;> fin_cases j <;> decide),
      by rw [h.rank]⟩

end GI.Geck

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem SplitExceptional.generators (h : SplitExceptional.{u,v} T) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 5410 := by
  obtain ⟨I,M,N,_,_,_,P,_,b,hb,E,_,_,p,hp,hk⟩ := h
  rcases hb.alternatives with hdim|⟨hl,hr⟩
  · have hi : 0 < b.support.card := by
      rcases hb with h|h|h|h|h <;> rw [h.rank] <;> decide
    obtain ⟨i,_⟩ := Finset.card_pos.mp hi
    let _ : Nonempty I := ⟨i⟩
    exact ((Geck.split_bound p hp hk).mono (Nat.pow_le_pow_left hdim _)).generators
  obtain ⟨xs,hg,hs⟩ := hl.image_generators p hp
  exact ⟨xs,hg,by omega⟩

end GI.Simple
