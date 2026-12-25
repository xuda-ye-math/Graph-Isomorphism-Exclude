module

public import GITheory.Auxiliary.SingleExponential.Forest.Count

@[expose] public section

/-!
# Setwise stabilizers and local actions

A local observation uses both the parent and the particular child set.
It is independent of the rest of the tree. In particular, retaining a
child set under refinement retains every previously imposed restriction
on that action.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} {u v : Finset X} {c : Finset (Finset X)} {g : Perm X}

def scope (u : Finset X) (c : Finset (Finset X)) : Subgroup (Perm X) :=
  Primitive.setwise ⊤ u ⊓ (Primitive.setwise ⊤ c).comap (regions X)

theorem mem_scope : g ∈ scope u c ↔ Stable g u ∧ Stable (regions X g) c :=
  ⟨fun h => ⟨fun _ => (h.1.2 _).symm,fun _ => (h.2.2 _).symm⟩,
    fun h => ⟨⟨Subgroup.mem_top _,fun _ => (h.1 _).symm⟩,
      ⟨Subgroup.mem_top _,fun _ => (h.2 _).symm⟩⟩⟩

def observe (u : Finset X) (c : Finset (Finset X)) : scope u c →* Perm c :=
  induced (scope u c).subtype c fun g v hv => ((mem_scope.mp g.property).2 v).mpr hv

def look (H : Subgroup (Perm X)) (u : Finset X) (c : Finset (Finset X)) :=
  (H.subgroupOf (scope u c)).map (observe u c)

theorem look_mono {K H : Subgroup (Perm X)} (h : K ≤ H) : look K u c ≤ look H u c :=
  Subgroup.map_mono (fun _ he => h he)

namespace Tree

variable [Fintype X] [DecidableEq X] (T : Tree X) {K H : Subgroup (Perm X)}

def aut : Subgroup (Perm X) := (Primitive.setwise ⊤ T.nodes).comap (regions X)

omit [DecidableEq X] in
theorem mem_aut : g ∈ T.aut ↔ ∀ u ∈ T.nodes, regions X g u ∈ T.nodes :=
  ⟨fun h u hu => (h.2 u).mp hu,fun h => ⟨Subgroup.mem_top _,fun u => (carry h u).symm⟩⟩

theorem aut_star : (star X).aut = ⊤ := by
  apply top_unique
  intro g _
  apply (star X).mem_aut.mpr
  intro u hu
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hu).2 with ⟨rfl,h⟩ | ⟨x,rfl⟩
  · exact .inl ⟨by ext; simp,by rwa [move_card]⟩
  exact .inr ⟨g x,by ext; simp [Equiv.symm_apply_eq]⟩

theorem transport_child (hg : g ∈ T.aut) :
    v ∈ T.children u → regions X g v ∈ T.children (regions X g u) := by
  intro h
  obtain ⟨hv,hvu,hm⟩ := T.child.mp h
  refine T.child.mpr ⟨T.mem_aut.mp hg _ hv,
    ⟨(move_subset g).mpr hvu.1,fun e => hvu.2 ((move_subset g).mp e)⟩,?_⟩
  intro w hw hle hlt
  obtain ⟨t,rfl⟩ := (regions X g).surjective w
  have ht := T.mem_aut.mp (T.aut.inv_mem hg) _ hw
  rw [map_inv,Perm.inv_def,symm_apply_apply] at ht
  exact (move_subset g).mpr (hm _ ht ((move_subset g).mp hle)
    ⟨(move_subset g).mp hlt.1,fun e => hlt.2 ((move_subset g).mpr e)⟩)

theorem stable_children (hg : g ∈ T.aut) (hu : Stable g u) :
    Stable (regions X g) (T.children u) := by
  apply carry
  intro v hv
  have := T.transport_child hg hv
  rwa [move_eq.mpr hu] at this

theorem in_scope (hg : g ∈ T.aut) (hu : Stable g u) : g ∈ scope u (T.children u) :=
  mem_scope.mpr ⟨hu,T.stable_children hg hu⟩

abbrev image (H : Subgroup (Perm X)) (u : Finset X) := look H u (T.children u)

theorem quiet (ha : H ≤ T.aut) :
    T.image H u = ⊥ ↔ ∀ g ∈ H, Stable g u → ∀ v ∈ T.children u, Stable g v := by
  constructor
  · intro he g hg hu v hv
    let k : scope u (T.children u) := ⟨g,T.in_scope (ha hg) hu⟩
    have hm : observe u (T.children u) k ∈ T.image H u := ⟨k,hg,rfl⟩
    rw [he,Subgroup.mem_bot] at hm
    exact move_eq.mp (congrArg Subtype.val (DFunLike.congr_fun hm (⟨v,hv⟩ : T.children u)))
  intro h
  apply bot_unique
  rintro _ ⟨g,hg,rfl⟩
  exact Subgroup.mem_bot.mpr (Perm.ext fun v => Subtype.ext (move_eq.mpr
    (h g.val hg (mem_scope.mp g.property).1 v.val v.property)))

theorem trivial_of_small (h : u.card ≤ 1) : T.image H u = ⊥ := by
  unfold image
  rw [T.small h]
  exact Subsingleton.elim _ _

end Tree
end GI.Auxiliary.SingleExponential.Forest
