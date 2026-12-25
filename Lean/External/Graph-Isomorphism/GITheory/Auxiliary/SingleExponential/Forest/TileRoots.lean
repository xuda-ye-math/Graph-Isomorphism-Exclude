module

public import GITheory.Auxiliary.SingleExponential.Forest.Tiles

@[expose] public section

/-!
# The reduced forest inside and outside an aligned class

Fixing any nonempty subregion of a fiber fixes the entire fiber.
Consequently local actions below its aligned roots are unchanged in
the fiber stabilizer. Outside the aligned class the other top domains
already give individually fixed roots.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

theorem fiber_labels_fixed (h : R.Thin u) (i : T.children u.val) (v : R.members u) :
    Fixed ((R.fibers u h).localGroup i) (R.labels u v i).val := by
  rintro _ ⟨g,hg,rfl⟩
  have he : (R.project u g).val i = i := hg
  exact move_eq.mp ((R.aligned u v g i).trans (congrArg (fun j => (R.labels u v j).val) he))

theorem fiber_image (h : R.Thin u) (i : T.children u.val)
    {w : Finset X} (hw : w ∈ T.nodes) (hle : w ⊆ R.tile u i) :
    T.image ((R.fibers u h).localGroup i) w = T.image H w := by
  refine le_antisymm (look_mono (Subgroup.map_subtype_le _)) ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨x,hx⟩ := T.inhabited _ hw
  have hs := (mem_scope.mp g.property).1
  have hm : (⟨g.val,hg⟩ : H) ∈ (R.fibers u h).stabilizer i :=
    (R.fibers u h).stabilizes i (hle hx) (hle ((hs x).mpr hx))
  exact ⟨g,⟨_,hm,rfl⟩,rfl⟩

theorem fiber_reduced (h : R.Thin u) : (R.fibers u h).Reduced T := by
  intro i g _ x hx _
  obtain ⟨v,hv⟩ := (R.mem_tile u).mp hx
  have hle : (R.labels u v i).val ⊆ R.tile u i := fun _ hy => (R.mem_tile u).mpr ⟨v,hy⟩
  refine ⟨_,(T.child.mp (R.labels u v i).property).1,hv,hle,R.fiber_labels_fixed u h i v,?_⟩
  intro w hw hsub
  have hr := R.reduced.large (T.active_mono (H := H) (Subgroup.map_subtype_le _) hw)
  exact ⟨hr.1,(R.fiber_image u h i (T.active_node hw) (hsub.trans hle)).trans hr.2⟩

theorem top_outside {v : T.tops H} {x : X} (hv : x ∈ v.val) (hx : x ∉ R.area u) :
    (R.project u).ker ≠ (R.project v).ker := by
  intro he
  exact hx (Finset.mem_biUnion.mpr ⟨_,(R.member u v).mpr he,hv⟩)

theorem outside_reduced : T.ReducedOn H (R.area u)ᶜ := by
  intro g hg x hx hm
  obtain ⟨v,hv,hxv⟩ := T.top_covers R.valid hg hm
  have hd := R.disjoint_area u ⟨v,hv⟩ (R.top_outside u hxv (Finset.mem_compl.mp hx))
  refine ⟨v,T.top_node hv,hxv,?_,T.top_fixed R.valid hv,fun _ hw _ => R.reduced.large hw⟩
  exact fun y hy => Finset.mem_compl.mpr
    (Finset.disjoint_right.mp hd (R.self_le ⟨v,hv⟩ hy))

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
