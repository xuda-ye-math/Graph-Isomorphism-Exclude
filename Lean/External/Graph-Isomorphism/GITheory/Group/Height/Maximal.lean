module

public import GITheory.Group.Height.Central

@[expose] public section

/-!
# A self-centralizing normal central extension of a layer

If the centralizer is too large then, modulo the center, a smallest
ambient normal subgroup in that centralizer can be adjoined as a
disjoint direct factor.
-/

namespace GI.Height

universe u

open Function Subgroup

variable {G H : Type u} [Group G] [Group H]

namespace CentralLayer

theorem enlarge {K : Subgroup G} [K.Normal] (h : CentralLayer K)
    (q : G →* H) (hq : Surjective q)
    (he : q.ker = K ⊓ centralizer (K : Set G))
    (M : Subgroup H) [M.Normal] (hm : Layer M)
    (hle : M ≤ (centralizer (K : Set G)).map q) (hne : M ≠ ⊥) :
    ∃ J : Subgroup G, J.Normal ∧ CentralLayer J ∧ K < J := by
  let D := centralizer (K : Set G)
  have hk : q.ker ≤ K := he.le.trans inf_le_left
  have hd : q.ker ≤ D := he.le.trans inf_le_right
  have hn := (inferInstance : K.Normal).map q hq
  have hdis : Disjoint (K.map q) M := by
    apply disjoint_def.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := hy
    have hx' : x ∈ (D.map q).comap q := hle hy'
    rw [comap_map_eq_self hd] at hx'
    exact MonoidHom.mem_ker.mp (he.ge ⟨hx,hx'⟩)
  let P := K.map q ⊔ M
  let J := P.comap q
  have hP : Layer P := (h.center_image q he).sup hm hdis
  have hKJ : K ≤ J := map_le_iff_le_comap.mp le_sup_left
  have hJK : J ≤ K ⊔ D := by
    have h : P ≤ (K ⊔ D).map q := by
      rw [Subgroup.map_sup]
      exact sup_le_sup le_rfl hle
    exact (comap_mono (f := q) h).trans (comap_map_eq_self (hk.trans le_sup_left)).le
  have hz : q.ker ≤ centralizer (J : Set G) := by
    have hzK : K ≤ centralizer (q.ker : Set G) := le_centralizer_iff.mp hd
    have hzD : D ≤ centralizer (q.ker : Set G) := centralizer_le hk
    exact le_centralizer_iff.mpr (hJK.trans (sup_le hzK hzD))
  refine ⟨J,inferInstance,⟨P,inferInstance,q.subgroupComap P,q.subgroupComap_surjective P hq,
    ?_,hP⟩,hKJ,?_⟩
  · intro x hx
    have hc : x.val ∈ q.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp (hz hc) _ y.property)
  intro h
  apply hne
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := hq y
  have hx : x ∈ J := (show M ≤ P from le_sup_right) hy
  exact mem_bot.mpr (disjoint_def.mp hdis ⟨x,h hx,rfl⟩ hy)

theorem exists_large (G : Type u) [Group G] [Finite G] :
    ∃ K : Subgroup G, K.Normal ∧ CentralLayer K ∧ centralizer (K : Set G) ≤ K := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.Normal ∧ CentralLayer K}
  obtain ⟨K,⟨hn,hk⟩,hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨⊥,inferInstance,of_layer (fun _ _ _ => Subsingleton.elim _ _)⟩
  refine ⟨K,hn,hk,?_⟩
  let D := centralizer (K : Set G)
  let Z := K ⊓ D
  let q := QuotientGroup.mk' Z
  have he : q.ker = Z := QuotientGroup.ker_mk' Z
  have hq : Surjective q := QuotientGroup.mk'_surjective Z
  have := (inferInstance : D.Normal).map q hq
  by_contra h
  have hne : D.map q ≠ ⊥ := fun heq =>
    h (((D.map_eq_bot_iff.mp heq).trans he.le).trans inf_le_left)
  obtain ⟨M,_,hle,hm⟩ := exists_minimalNormal (D.map q) hne
  obtain ⟨J,hn',hj,hlt⟩ := hk.enlarge q hq he M (Layer.minimal hm) hle hm.nontrivial
  exact hlt.not_ge (hmax ⟨hn',hj⟩ hlt.le)

end CentralLayer
end GI.Height


