module

public import GITheory.Auxiliary.SingleExponential.Forest.Pieces

@[expose] public section

/-!
# Balancing the three independent parts

Among subcollections reaching one quarter of the full degree, take one
minimal by cardinality. Removing a single domain falls below the target,
so the chosen mass is at most one third of the degree. Repeat once on
the complement. The remaining mass then lies between a third and a half.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Pieces

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}
  (P : Pieces H) {A B : Finset (Finset X)}

theorem mass : ∑ d ∈ P.sets, d.card = Fintype.card X := by
  exact (Finset.card_biUnion P.separate.disjoint).symm.trans
    ((congrArg Finset.card P.full).trans Finset.card_univ)

theorem union_independent (ha : A ⊆ P.sets) : Independent H (A.biUnion id) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty]
    exact Independent.pointwise (by simp)
  | @insert d A hd ih =>
    obtain ⟨hd',ha⟩ := Finset.insert_subset_iff.mp ha
    rw [Finset.biUnion_insert]
    refine (P.independent d hd').union (ih ha) ?_
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,hx'⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (P.separate.disjoint hd' (ha he)
      (fun h => hd (h.symm ▸ he))) hx hx'

theorem union_disjoint (ha : A ⊆ P.sets) (hb : B ⊆ P.sets) (hd : Disjoint A B) :
    Disjoint (A.biUnion id) (B.biUnion id) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨d,hd',hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨e,he,hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (P.separate.disjoint (ha hd') (hb he)
    (fun h => Finset.disjoint_left.mp hd hd' (h.symm ▸ he))) hx hy

theorem quarter (ha : A ⊆ P.sets) (hs : Fintype.card X ≤ 4 * ∑ d ∈ A, d.card) :
    ∃ B ⊆ A, Fintype.card X ≤ 4 * (∑ d ∈ B, d.card) ∧
      3 * (∑ d ∈ B, d.card) ≤ Fintype.card X := by
  let c := A.powerset.filter fun B => Fintype.card X ≤ 4 * ∑ d ∈ B, d.card
  obtain ⟨B,hb,hm⟩ := Finset.exists_min_image c Finset.card
    ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,hs⟩⟩
  obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hb
  have h := Finset.mem_powerset.mp hb
  refine ⟨B,h,hl,?_⟩
  rcases B.eq_empty_or_nonempty with rfl|⟨d,hd⟩
  · simp
  have he : 4 * (∑ e ∈ B.erase d, e.card) < Fintype.card X := by
    by_contra! hn
    exact (Finset.card_erase_lt_of_mem hd).not_ge (hm _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans h),hn⟩))
  have := P.small d (ha (h hd))
  rw [← Finset.add_sum_erase _ _ hd]
  omega

def Whole (d : Finset X) := ∀ a ∈ P.sets, a ⊆ d ∨ Disjoint a d

theorem whole_union (h : A ⊆ P.sets) : P.Whole (A.biUnion id) := by
  intro a ha
  by_cases he : a ∈ A
  · exact .inl (fun _ hx => Finset.mem_biUnion.mpr ⟨a,he,hx⟩)
  right
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,hb,hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (P.separate.disjoint ha (h hb) (fun e => he (e.symm ▸ hb))) hx hy

theorem whole_independent {d : Finset X} (h : P.Whole d) : Independent H d := by
  let A := P.sets.filter fun a => a ⊆ d
  have e : A.biUnion id = d := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · exact fun ⟨a,ha,hx⟩ => (Finset.mem_filter.mp ha).2 hx
    intro hx
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp
      (show x ∈ P.sets.biUnion id from P.full.symm ▸ Finset.mem_univ _)
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,(h _ ha).resolve_right
      (fun hn => Finset.disjoint_left.mp hn hxa hx)⟩,hxa⟩
  exact e ▸ P.union_independent (show A ⊆ P.sets from Finset.filter_subset _ _)

theorem balanced :
    ∃ d e : Finset X, P.Whole d ∧ P.Whole e ∧ Disjoint d e ∧
      Fintype.card X ≤ 4 * d.card ∧ 3 * d.card ≤ Fintype.card X ∧
      Fintype.card X ≤ 4 * e.card ∧ 3 * e.card ≤ Fintype.card X := by
  obtain ⟨A,ha,hA,hA'⟩ := P.quarter (Finset.Subset.refl _) (by rw [P.mass]; omega)
  have hr := Finset.sum_sdiff ha (f := Finset.card)
  rw [P.mass] at hr
  obtain ⟨B,hb,hB,hB'⟩ := P.quarter (Finset.sdiff_subset (s := P.sets) (t := A)) (by omega)
  have hb' : B ⊆ P.sets := hb.trans Finset.sdiff_subset
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp (hb hy)).2 hx)
  refine ⟨_,_,P.whole_union ha,P.whole_union hb',P.union_disjoint ha hb' hd,?_⟩
  rw [Finset.card_biUnion (P.separate.subset ha).disjoint,
    Finset.card_biUnion (P.separate.subset hb').disjoint]
  exact ⟨hA,hA',hB,hB'⟩

end GI.Auxiliary.SingleExponential.Forest.Pieces
