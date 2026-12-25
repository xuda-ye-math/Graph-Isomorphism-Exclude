module

public import GITheory.Auxiliary.SingleExponential.Forest.Subnormal

@[expose] public section

/-!
# Reduced actions on selected subtrees

The selected letters need not be the entire domain. Each moved letter
lies under an individually fixed root, and all the active vertices under
that root are reduced. This includes a collection of aligned fibers as
well as the complement of an entire class.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H J : Subgroup (Perm X)} {u r D : Finset X} {x : X}

def Fixed (H : Subgroup (Perm X)) (u : Finset X) := ∀ g ∈ H, Stable g u

def ReducedOn (T : Tree X) (H : Subgroup (Perm X)) (D : Finset X) : Prop :=
  ∀ g ∈ H, ∀ x ∈ D, g x ≠ x → ∃ r ∈ T.nodes, x ∈ r ∧ r ⊆ D ∧ Fixed H r ∧
    ∀ u ∈ T.active H, u ⊆ r → T.LargeAt H u

theorem Reduced.all (hr : T.Reduced H) : T.ReducedOn H Finset.univ :=
  fun _ _ x _ _ => ⟨_,T.root x,Finset.mem_univ _,Finset.Subset.refl _,
    fun _ _ _ => by simp,fun _ hu _ => hr.large hu⟩

theorem active_mono (T : Tree X) (hj : J ≤ H) : T.active J ⊆ T.active H := by
  intro u hu
  obtain ⟨hu,hne⟩ := T.mem_active.mp hu
  exact T.mem_active.mpr ⟨hu,fun he => hne (bot_unique ((look_mono hj).trans he.le))⟩

theorem active_below (ha : J ≤ T.aut) (hr : r ∈ T.nodes) (hf : Fixed J r)
    (hx : x ∈ r) {g : Perm X} (hg : g ∈ J) (hm : g x ≠ x) :
    ∃ u ∈ T.active J, u ⊆ r ∧ Fixed J u := by
  classical
  let b := T.nodes.filter fun u => x ∈ u ∧ u ⊆ r ∧ Fixed J u
  obtain ⟨u,hu,hs⟩ := Finset.exists_min_image b Finset.card
    ⟨r,Finset.mem_filter.mpr ⟨hr,hx,Finset.Subset.refl _,hf⟩⟩
  obtain ⟨hu,hx,hle,hfu⟩ := Finset.mem_filter.mp hu
  have hc := Finset.one_lt_card.mpr ⟨x,hx,g x,(hfu _ hg x).mpr hx,Ne.symm hm⟩
  obtain ⟨w,hw,hxw⟩ := T.cover hx hc
  obtain ⟨hw',hwu,_⟩ := T.child.mp hw
  refine ⟨u,T.mem_active.mpr ⟨hu,?_⟩,hle,hfu⟩
  intro he
  have hfw : Fixed J w := fun k hk => (T.quiet ha).mp he _ hk (hfu _ hk) _ hw
  exact (Finset.card_lt_card hwu).not_ge (hs w
    (Finset.mem_filter.mpr ⟨hw',hxw,hwu.1.trans hle,hfw⟩))

theorem ReducedOn.locate_vertex (hr : T.ReducedOn H D) (ha : H ≤ T.aut) {M : Subgroup H}
    {g : H} (hg : g ∈ M) (hx : x ∈ D) (hm : g.val x ≠ x) :
    ∃ u ∈ T.active (M.map H.subtype), u ⊆ D ∧ T.LargeAt H u ∧ M ≤ T.stab H u := by
  obtain ⟨r,hr,hxr,hle,hf,hb⟩ := hr g.val g.property x hx hm
  have hJ := Subgroup.map_subtype_le M
  obtain ⟨u,hu,hur,hfu⟩ := active_below (hJ.trans ha) hr
    (fun _ hk => hf _ (hJ hk)) hxr (show g.val ∈ M.map H.subtype from ⟨g,hg,rfl⟩) hm
  exact ⟨u,hu,hur.trans hle,hb _ (T.active_mono hJ hu) hur,
    fun k hk => (T.stab_iff ha).mpr (hfu _ ⟨k,hk,rfl⟩)⟩

variable {M : Subgroup H}

theorem view_trivial (h : M ≤ T.stab H u) (hle : u ⊆ D) (g : M)
    (hg : ∀ x ∈ D, g.val.val x = x) : view h g = 1 := by
  apply Subtype.ext
  ext v : 1
  apply Subtype.ext
  apply move_eq_of_mem
  intro x hx
  change g.val.val x ∈ v.val
  rw [hg _ (hle ((T.child.mp v.property).2.1.1 hx))]
  exact hx

variable {Y : Type} [Group Y] [Finite Y]

theorem ReducedOn.series (hr : T.ReducedOn H D) (ha : H ≤ T.aut)
    (q : H →* Y) (hq : Function.Surjective q)
    (hk : ∀ g : H, q g = 1 ↔ ∀ x ∈ D, g.val x = x) : Series Y := by
  apply Series.of_subnormal_images
  intro N hn hne
  let M := N.comap q
  have hm : M.IsSubnormal := hn.comap q
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨y,hy,hy'⟩ := N.exists_ne_one_of_nontrivial
  obtain ⟨g,rfl⟩ := hq y
  have hh := mt (hk g).mpr hy'
  push Not at hh
  obtain ⟨x,hx,hgx⟩ := hh
  obtain ⟨u,hu,hle,hl,hs⟩ := hr.locate_vertex ha (M := M) (g := g) hy hx hgx
  have hp := q.subgroupComap_surjective N hq
  have hi := hl.simple
  obtain ⟨p,he⟩ := Simple.descend _ hp (view hs) (by
    intro k he
    exact MonoidHom.mem_ker.mpr (view_trivial hs hle k
      ((hk k.val).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp he)))))
  refine ⟨_,_,_,inferInstance,p,?_,hl.series⟩
  intro z
  obtain ⟨k,rfl⟩ := view_onto hl hm hu hs z
  exact ⟨_,he k⟩

theorem Reduced.series (hr : T.Reduced H) (ha : H ≤ T.aut) : Series H := by
  refine hr.all.series ha (MonoidHom.id H) Function.surjective_id ?_
  intro g
  exact ⟨fun h _ _ => by change g = 1 at h; rw [h]; rfl,
    fun h => Subtype.ext (Perm.ext fun x => h x (Finset.mem_univ _))⟩

end GI.Auxiliary.SingleExponential.Forest.Tree
