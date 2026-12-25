module

public import GITheory.Abelian.Preliminary.Direct.Action

@[expose] public section

/-!
# Independent corrections for one kernel class

Intersect all residual kernels with the kernels of the actions outside
a fixed class. The image in the chosen coordinate still contains the
entire accepted subgroup. Only perfectness and the intrinsic normal
subgroup test are used.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Height GI.Faithful.Linked Subgroup Function

variable {D : Type*} [Group D] {U V : Type} [Group U] [Group V] [Finite U] [Finite V]

theorem kernel_compare (q : D →* U) (p : D →* V)
    (hq : Surjective q) (hp : Surjective p) (hk : q.ker ≤ p.ker) :
    mass V ≤ mass U ∧ (mass V = mass U → q.ker = p.ker) := by
  obtain ⟨u,hu⟩ := Simple.descend q hq p hk
  have onto : Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨q x,hu x⟩
  have he := mass.surjection u onto
  refine ⟨by omega,fun hm => le_antisymm hk ?_⟩
  have : Subsingleton u.ker := by
    by_contra! h
    have := mass.pos u.ker
    omega
  intro x hx
  have h : q x ∈ u.ker := MonoidHom.mem_ker.mpr ((hu x).trans (MonoidHom.mem_ker.mp hx))
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (Subsingleton.elim (⟨q x,h⟩ : u.ker) 1))

theorem forced {E : Subgroup U} [E.Normal] (h : Heavy.Accept E)
    (f : D →* U) (hf : Surjective f) (N : Subgroup D) [N.Normal]
    (hne : ¬ N ≤ ((action E).comp f).ker) : E ≤ N.map f := by
  refine (h.separation _ ((inferInstance : N.Normal).map f hf)).resolve_right ?_
  intro hc
  exact hne (fun x hx => MonoidHom.mem_ker.mpr
    ((central_iff E (f x)).mpr (hc (mem_map_of_mem _ hx))))

variable {I : Type*} {K : I → Type} [∀ i, Group (K i)]
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] (f : ∀ i, D →* K i)

abbrev row (i : I) : D →* Action (E i) := (action (E i)).comp (f i)

abbrev residual (i : I) : D →* K i ⧸ E i := (QuotientGroup.mk' (E i)).comp (f i)

def blocks (i : I) := (row E f i).ker

theorem mem_residual (i : I) (x : D) :
    x ∈ (residual E f i).ker ↔ f i x ∈ E i := QuotientGroup.eq_one_iff _

variable [Finite I] [∀ i, Finite (K i)]

theorem support (h : ∀ i, Heavy.Accept (E i)) (hf : ∀ i, Surjective (f i))
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (i : I) (x : K i) (hx : x ∈ E i) :
    ∃ d : D, f i d = x ∧ (∀ j, f j d ∈ E j) ∧
      ∀ j, blocks E f j ≠ blocks E f i → row E f j d = 1 := by
  have hp : ∀ j, Surjective (row E f j) := fun j => (action_surjective _).comp (hf j)
  have : Group.IsPerfect (E i) := (h i).perfect
  let R := fun j => (residual E f j).ker
  let S : Set I := {j | blocks E f j ≠ blocks E f i}
  have a : E i ≤ (⨅ j ∈ Set.univ, R j).map (f i) := by
    refine perfect_images _ _ (hf i) R _ (Set.toFinite _) (fun _ _ => inferInstance) ?_
    intro j _
    apply forced (h i) _ (hf i)
    intro le
    obtain ⟨e⟩ := equiv j i
    exact (smaller (h j) (h i) e).not_ge (kernel_compare (residual E f j) (row E f i)
      ((QuotientGroup.mk'_surjective _).comp (hf j)) (hp i) le).1
  have b : E i ≤ (⨅ j ∈ S, blocks E f j).map (f i) := by
    refine perfect_images _ _ (hf i) (blocks E f) S (Set.toFinite _)
      (fun j _ => (row E f j).normal_ker) ?_
    intro j hj
    have : (blocks E f j).Normal := (row E f j).normal_ker
    apply forced (h i) _ (hf i)
    intro le
    obtain ⟨e⟩ := equiv i j
    exact hj ((kernel_compare _ _ (hp j) (hp i) le).2 (same (h i) (h j) e))
  have : (⨅ j ∈ Set.univ, R j).Normal :=
    normal_iInf_normal (fun _ => normal_iInf_normal fun _ => inferInstance)
  have : (⨅ j ∈ S, blocks E f j).Normal :=
    normal_iInf_normal (fun j => normal_iInf_normal fun _ => (row E f j).normal_ker)
  obtain ⟨d,hd,eq⟩ := perfect_inf _ _ _ _ a b hx
  exact ⟨d,eq,fun j => (mem_residual E f j d).mp
    (mem_iInf.mp (mem_iInf.mp hd.1 j) (Set.mem_univ j)),
    fun j hj => MonoidHom.mem_ker.mp (mem_iInf.mp (mem_iInf.mp hd.2 j) hj)⟩

end GI.Abelian.Preliminary.Direct
