module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Restrict
public import GIReduce.Bound.Height.AlignedTables.Projected

@[expose] public section

/-!
# Complete panels for the common residuals

A side is restricted to a subgroup of the common group. Its selected classes
need not coincide with the set of active residuals. Within each class the
active conjugation kernels propagate in both directions. Inactive rows are
silent on every homogeneous element.
-/

namespace GI.Faithful.Linked.Presented.Cuts

open Function Subgroup

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)
    (D : Subgroup G) (hD : Surjective (x.P.top.comp D.subtype))

noncomputable def projected : Panel T.window D := T.onSource.along D.subtype hD

theorem projected_silent (hd : T.Detected) (i : Fin k) (g : D)
    (hg : x.P.top g.val = 1) :
    (T.projected D hD).Silent i g ↔
      x.P.original.coordinate i ⟨g.val,hg⟩ ∈ centralizer (T.removed i : Set (x.Source i)) :=
  T.silent_source hd i ⟨g.val,hg⟩

theorem off_silent (hd : T.Detected) (i : Fin k) (hi : ¬ T.select i = true) (g : D)
    (hg : x.P.top g.val = 1) :
    (T.projected D hD).Silent i g := by
  rw [T.projected_silent D hD hd i g hg,removed,ite_eq_right hi]
  apply mem_centralizer_iff.mpr
  intro w hw
  rw [mem_bot.mp hw,one_mul,mul_one]

end GI.Faithful.Linked.Presented.Cuts

namespace GI.Faithful.Linked.Presented.Common.Inside

open Function GI.Height GI.Height.Alignment Subgroup

variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] [DecidableEq Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {C : x.Common} {A : x.Side}
    (a : C.Inside A) {Φ : ℝ} (S : Schedule A.projection Φ) (z : A.projection.hull)
    (U : GeneratorCoset C.group) (hu : U.solutions = a.shifted S z)
    (T : C.presented.Cuts) (hd : T.Detected) (ha : S.links.Aligned a.embed T.level)
    (hU : Surjective (C.projection.top.comp (listGroup U.generators).subtype))

include hu hd ha

theorem transfer {i j : Fin k} (hi : T.select i = true) (hj : T.select j = true)
    (he : S.links.Related i j) (g : listGroup U.generators) (hg : C.projection.top g.val = 1)
    (hs : (T.projected _ hU).Silent i g) : (T.projected _ hU).Silent j g := by
  rcases he with rfl|⟨hb,he⟩
  · exact hs
  let y : C.projection.top.ker := ⟨g.val,hg⟩
  let w : S.links.restricted a.embed := ⟨_, (a.homogeneous_iff S z U hu y).mp g.property⟩
  rw [T.projected_silent _ hU hd i g hg, Cuts.removed,ite_eq_left hi] at hs
  rw [T.projected_silent _ hU hd j g hg, Cuts.removed,ite_eq_left hj]
  exact ha.propagate hb he.symm w hs

theorem same {i j : Fin k} (hi : T.select i = true) (hj : T.select j = true)
    (he : S.links.Related i j) : (T.projected _ hU).Same i j := by
  intro g hg
  exact ⟨a.transfer S z U hu T hd ha hU hi hj he g hg,
    a.transfer S z U hu T hd ha hU hj hi (S.links.related_equivalence.symm he) g hg⟩

theorem complete (h : C.Independent) : (T.projected _ hU).Complete := by
  intro i g hg
  by_cases hi : T.select i = true
  · let y : C.projection.top.ker := ⟨g.val,hg⟩
    obtain ⟨w,hw,he,ho⟩ := a.isolate S z U hu h y g.property i
    let v : listGroup U.generators := ⟨w.val,hw⟩
    refine ⟨v,w.property,?_,?_⟩
    · have hm : C.projection.top (g*v⁻¹).val = 1 := (y*w⁻¹).property
      apply (T.projected_silent _ hU hd i _ hm).mpr
      change C.projection.original.coordinate i (y*w⁻¹) ∈ _
      erw [map_mul,map_inv,he,mul_inv_cancel]
      exact one_mem _
    intro j hn
    by_cases hj : T.select j = true
    · have hne : ¬ S.links.Related i j :=
        fun hh => hn (a.same S z U hu T hd ha hU hj hi (S.links.related_equivalence.symm hh))
      apply (T.projected_silent _ hU hd j v w.property).mpr
      change C.projection.original.coordinate j w ∈ _
      rw [ho j hne]
      exact one_mem _
    exact T.off_silent _ hU hd j hj v w.property
  refine ⟨1,map_one _,?_,fun j _ => Panel.silent_one _ j⟩
  rw [inv_one,mul_one]
  exact T.off_silent _ hU hd i hi g hg

end GI.Faithful.Linked.Presented.Common.Inside
