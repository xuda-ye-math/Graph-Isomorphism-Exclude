module

public import GITheory.Auxiliary.SingleExponential.Forest.Domain

@[expose] public section

/-!
# Locating a simple quotient

Choose a minimal normal lift of the simple quotient and inspect a
moving root of that lift. Rigidity identifies its local action with
the quotient. Centerlessness extends this identification to the entire
vertex stabilizer, preserving the kernel on the original letters.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

theorem agreement {G S : Type*} [Group G] [Group S] {N J : Subgroup G} [N.Normal]
    (h : N ≤ J) (p : G →* S) (q : J →* S) (hc : Subgroup.center S = ⊥)
    (hp : Function.Surjective (p.comp N.subtype))
    (he : ∀ x : N, q (Subgroup.inclusion h x) = p x.val) (g : J) :
    q g = p g.val := by
  have hh : (q g)⁻¹ * p g.val ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨x,rfl⟩ := hp s
    let y := MulAut.conjNormal g.val x
    have hy : Subgroup.inclusion h y = g * Subgroup.inclusion h x * g⁻¹ :=
      Subtype.ext (MulAut.conjNormal_apply g.val x)
    have ha := he y
    rw [hy,map_mul,map_mul,map_inv,he,show y.val = _ from MulAut.conjNormal_apply g.val x,
      map_mul,map_mul,map_inv] at ha
    change p x.val * ((q g)⁻¹ * p g.val) = (q g)⁻¹ * p g.val * p x.val
    calc
      _ = (q g)⁻¹ * (q g * p x.val * (q g)⁻¹) * p g.val := by group
      _ = _ := by rw [ha]; group
  rw [hc,Subgroup.mem_bot] at hh
  exact (inv_mul_eq_one.mp hh)

namespace Tree

variable {X S : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {D : Finset X} [Group S]

theorem ReducedOn.locate (hr : T.ReducedOn H D) (ha : H ≤ T.aut)
    [IsSimpleGroup S] [Group.IsPerfect S] (p : H →* S) (hp : Function.Surjective p)
    (hk : ∀ g : H, (∀ x ∈ D, g.val x = x) → p g = 1) :
    ∃ u ∈ T.active H, u ⊆ D ∧ T.LargeAt H u ∧ ∃ e : T.image H u ≃* S,
      ∀ g : T.stab H u, e (T.atVertex H u g) = p g.val := by
  have : Finite S := Finite.of_surjective p hp
  obtain ⟨L⟩ := Position.exists_lift hp
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  obtain ⟨g,rfl⟩ := L.surjective s
  have hh := mt (hk g.val) hs
  push Not at hh
  obtain ⟨x,hx,hm⟩ := hh
  obtain ⟨u,hu,hle,hl,hj⟩ := hr.locate_vertex ha g.property hx hm
  have hi := hl.simple
  have hv := view_onto hl L.normal.isSubnormal hu hj
  have hker : (view hj).ker ≤ L.proj.ker := by
    by_contra hn
    have ht := L.rigid _ (Simple.map_ker_eq_top L.proj L.surjective (view hj) hn)
    obtain ⟨z,hne⟩ := exists_ne (1 : T.image H u)
    obtain ⟨m,rfl⟩ := hv z
    exact hne (MonoidHom.mem_ker.mp (ht.symm ▸ Subgroup.mem_top m))
  obtain ⟨e,he⟩ := Simple.equiv_of_kernel_le _ hv _ L.surjective hker
  exact ⟨u,T.active_mono (Subgroup.map_subtype_le _) hu,hle,hl,e,
    agreement hj p (e.toMonoidHom.comp (T.atVertex H u)) (hl.series.transport e).centerless
      L.surjective he⟩

theorem ReducedOn.loss (hr : T.ReducedOn H D) (ha : H ≤ T.aut)
    [Finite S] (q : H →* S) (hq : Function.Surjective q)
    (hk : ∀ g : H, q g = 1 ↔ ∀ x ∈ D, g.val x = x)
    (N : Subgroup S) [N.Normal] (hn : N ≠ ⊤) :
    ∃ u ∈ T.active H, u ⊆ D ∧ ∀ g : H, q g ∈ N →
      GI.Position.Batches.Mixed.Stable g.val u → ∀ v ∈ T.children u,
      GI.Position.Batches.Mixed.Stable g.val v := by
  have : Nontrivial (S ⧸ N) := QuotientGroup.nontrivial_iff.mpr hn
  obtain ⟨M,_,hs⟩ := exists_simple_quotient (S ⧸ N)
  let f := (QuotientGroup.mk' M).comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have := ((hr.series ha q hq hk).image f hf).perfect
  obtain ⟨u,hu,hle,_,e,he⟩ := hr.locate ha (f.comp q) (hf.comp hq)
    (fun g hg => by rw [MonoidHom.comp_apply,(hk _).mpr hg,map_one])
  refine ⟨u,hu,hle,?_⟩
  rintro ⟨g,hg⟩ hN hgu v hv
  let k : T.stab H u := ⟨⟨g,hg⟩,(T.stab_iff ha).mpr hgu⟩
  have h1 : T.atVertex H u k = 1 := by
    apply e.injective
    rw [he,map_one]
    change QuotientGroup.mk' M (QuotientGroup.mk' N (q ⟨g,hg⟩)) = 1
    rw [show QuotientGroup.mk' N (q ⟨g,hg⟩) = 1 from (QuotientGroup.eq_one_iff _).mpr hN,
      map_one]
  exact move_eq.mp (congrArg (fun t : T.image H u => (t.val ⟨v,hv⟩).val) h1)

end Tree
end GI.Auxiliary.SingleExponential.Forest
