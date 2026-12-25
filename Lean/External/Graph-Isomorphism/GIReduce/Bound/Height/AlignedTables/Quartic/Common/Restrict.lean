module

public import GIReduce.Bound.Height.Normalize.Rows
public import GITheory.Group.Height.Alignment.Classes

@[expose] public section

/-!
# Isolating one linked class in a common group

Independence of the common envelope gives a lift of any selection of
homogeneous rows. Retaining a whole linked class preserves the shifted
expanded constraints of one side.
-/

namespace GI.Faithful.Linked.Presented.Common

open GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {C : x.Common}

theorem Independent.single (h : C.Independent) (y : C.projection.top.ker) (i : Fin k) :
    ∃ w : C.projection.top.ker,
      C.projection.original.coordinate i w = C.projection.original.coordinate i y ∧
      ∀ j, j ≠ i → C.projection.original.coordinate j w = 1 := by
  let p := x.P.patch i (C.kernel y)
  let a : C.group := ⟨p.val,h y i⟩
  let w : C.projection.top.ker := ⟨a,Subtype.ext (MonoidHom.mem_ker.mp p.property)⟩
  refine ⟨w,(C.projection.coordinates_equal i w y).mpr ?_,?_⟩
  · exact fun _ hp => x.P.patch_inside i (C.kernel y) hp
  intro j hj
  exact (C.projection.coordinate_one j w).mpr fun _ hp =>
    x.P.patch_outside i (C.kernel y) (fun he => hj (hp.symm.trans he))

theorem Independent.keep (h : C.Independent) (y : C.projection.top.ker) (D : Finset (Fin k)) :
    ∃ w : C.projection.top.ker, ∀ i,
      C.projection.original.coordinate i w =
        if i ∈ D then C.projection.original.coordinate i y else 1 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,fun i => by erw [map_one]; simp⟩
  | @insert i D hi ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv,hv'⟩ := h.single y i
    refine ⟨v*w,fun j => ?_⟩
    erw [map_mul,hw]
    by_cases hj : j = i
    · subst j
      simp [hv,hi]
    simp [hv' j hj,hj]

variable [Finite G] {A : x.Side} (a : C.Inside A) {Φ : ℝ}
    (S : Schedule A.projection Φ) (z : A.projection.hull) (U : GeneratorCoset C.group)
    (hu : U.solutions = a.shifted S z)

include hu in
theorem Inside.homogeneous_iff (y : C.projection.top.ker) :
    y.val ∈ listGroup U.generators ↔
      (fun i => C.projection.original.coordinate i y) ∈ S.links.restricted a.embed := by
  have hr : U.rep ∈ a.shifted S z := hu ▸ (show U.rep ∈ U.solutions from mem_rightSet_self _ _)
  rw [← a.shifted_member S hr y,← hu]
  exact (mul_mem_rightSet _ _ _).symm

include hu in
theorem Inside.isolate (h : C.Independent) (y : C.projection.top.ker)
    (hy : y.val ∈ listGroup U.generators) (i : Fin k) :
    ∃ w : C.projection.top.ker, w.val ∈ listGroup U.generators ∧
      C.projection.original.coordinate i w = C.projection.original.coordinate i y ∧
      ∀ j, ¬ S.links.Related i j → C.projection.original.coordinate j w = 1 := by
  classical
  let D := Finset.univ.filter (S.links.Related i)
  have hD (j : Fin k) : j ∈ D ↔ S.links.Related i j := by simp [D]
  obtain ⟨w,hw⟩ := h.keep y D
  refine ⟨w,(a.homogeneous_iff S z U hu w).mpr ?_,?_,?_⟩
  · have hv := (a.homogeneous_iff S z U hu y).mp hy
    change (fun j => a.embed j (C.projection.original.coordinate j y)) ∈ S.links.expanded at hv
    change (fun j => a.embed j (C.projection.original.coordinate j w)) ∈ S.links.expanded
    intro b hb c he
    have hbc : S.links.Related b c := .inr ⟨hb,he.symm⟩
    have heq : b ∈ D ↔ c ∈ D := by
      rw [hD,hD]
      exact ⟨fun t => S.links.related_equivalence.trans t hbc,
        fun t => S.links.related_equivalence.trans t (S.links.related_equivalence.symm hbc)⟩
    by_cases hm : b ∈ D
    · simpa only [hw b,hw c,ite_eq_left hm,ite_eq_left (heq.mp hm)] using hv b hb c he
    refine ⟨1,?_,?_⟩
    · dsimp only
      erw [hw b,ite_eq_right hm,map_one,map_one,map_one]
    dsimp only
    erw [hw c,ite_eq_right (mt heq.mpr hm),map_one,map_one,map_one]
  · rw [hw,ite_eq_left ((hD i).mpr (.inl rfl))]
  intro j hj
  rw [hw,ite_eq_right (mt (hD _).mp hj)]

end GI.Faithful.Linked.Presented.Common
