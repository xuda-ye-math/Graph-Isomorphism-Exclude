module

public import GITheory.Bound.Linked.Support
public import GITheory.Group.Composition
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# The action of a source row stabilizer

For a fixed source row, use the original action on that fiber and
the identity off it. This homomorphism is defined on the entire
stabilizer. The projected order can be bounded using a few points
of the original action even if the fiber is very large.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X) (i : I)

def labels := S.rows.comap S.top

abbrev isotropy := S.labels.stabilizer i

theorem inside (g : S.isotropy i) {x : X} (hx : x ∈ S.fiber i) :
    S.points.act x g.val ∈ S.fiber i :=
  S.relocate (show S.rows.act i (S.top g.val) = i from g.property) hx

variable [DecidablePred (· ∈ S.fiber i)]

def focused : RightAction (S.isotropy i) X where
  act x g := if x ∈ S.fiber i then S.points.act x g.val else x
  act_one x := by simp
  act_mul x g h := by
    by_cases hx : x ∈ S.fiber i
    · simp only [ite_eq_left hx,ite_eq_left (S.inside i g hx),Subgroup.coe_mul,RightAction.act_mul]
    simp only [ite_eq_right hx]

theorem focused_inside (g : S.isotropy i) {x : X} (hx : x ∈ S.fiber i) :
    (S.focused i).act x g = S.points.act x g.val := ite_eq_left hx

theorem focused_outside (g : S.isotropy i) {x : X} (hx : x ∉ S.fiber i) :
    (S.focused i).act x g = x := ite_eq_right hx

theorem focused_ker (g : S.isotropy i) :
    g ∈ (S.focused i).toPerm.ker ↔ ∀ x ∈ S.fiber i, S.points.act x g.val = x := by
  rw [RightAction.ker_iff_fixed]
  refine ⟨fun h x hx => (S.focused_inside i g hx).symm.trans (h x),fun h x => ?_⟩
  by_cases hx : x ∈ S.fiber i
  · exact (S.focused_inside i g hx).trans (h x hx)
  exact S.focused_outside i g hx

theorem focused_class {d : ℕ} (h : GammaHat d S.points.toPerm.range) :
    GammaHat d (S.focused i).toPerm.range := by
  let f := S.points.toPerm.comp (S.isotropy i).subtype
  let g := (S.focused i).toPerm
  have hf : f.range ≤ S.points.toPerm.range := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  have hk : f.rangeRestrict.ker ≤ g.rangeRestrict.ker := by
    rw [f.ker_rangeRestrict,g.ker_rangeRestrict]
    intro y hy
    exact (S.focused_ker i y).mpr (fun x _ => (S.points.ker_iff_fixed _).mp hy x)
  let q : {r : S.isotropy i →* g.range // f.rangeRestrict.ker ≤ r.ker} := ⟨g.rangeRestrict,hk⟩
  apply GammaHat.of_surjective (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective q) _
    (GammaHat.of_injective (Subgroup.inclusion hf) (Subgroup.inclusion_injective _) h)
  intro z
  obtain ⟨y,rfl⟩ := g.rangeRestrict_surjective z
  exact ⟨f.rangeRestrict y,f.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) q y⟩

end GI.Faithful.Linked.System
