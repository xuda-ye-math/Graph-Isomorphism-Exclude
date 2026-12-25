module

public import GIReduce.Bound.Enumeration.Ordinary.Source.Origin

@[expose] public section

/-!
# Source inheritance under quotients and repeated probes

A family of equivariant linear maps with zero joint kernel embeds
a module into a product of copies of its predecessor. For a simple
section, keep imposing zero on successive coordinates until the next
coordinate would kill its image. That coordinate alone then supplies
the image, on the original permutation domain.
-/

namespace GI.Vector.Source.Sourced

open GI.FiniteAlgebra

variable {p n : ℕ} [Fact p.Prime] {G D E V U W : Type} [Group G] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup U] [Module (ZMod p) U]
    [AddCommGroup W] [Module (ZMod p) W] {ρ : LinearRight (ZMod p) G V}
    {σ : LinearRight (ZMod p) D U} {τ : LinearRight (ZMod p) E W}

/-- Restrict along a group homomorphism and project the module. -/
theorem quotient (h : Sourced ρ n) (f : D →* G) (u : V →ₗ[ZMod p] U)
    (hu : Function.Surjective u) (he : ∀ g x, u (ρ.act (f g) x) = σ.act g (u x)) :
    Sourced σ n := by
  intro E W _ _ _ τ hs a R hr h0 hw
  apply h τ hs (f.comp a) (R.comap (u.prodMap LinearMap.id))
  · intro g v w h
    change (u v,w) ∈ R at h
    change (u (ρ.act (f (a g)) v),τ.act g w) ∈ R
    rw [he]
    exact hr g _ _ h
  · intro w h
    change (u 0,w) ∈ R at h
    rw [map_zero] at h
    exact h0 w h
  obtain ⟨y,w,h,hw⟩ := hw
  obtain ⟨v,rfl⟩ := hu y
  exact ⟨v,w,h,hw⟩

private theorem select {I : Type} (h : Sourced ρ n) (f : D →* G)
    (b : I → U →ₗ[ZMod p] V) (he : ∀ i g x, b i (σ.act g x) = ρ.act (f g) (b i x))
    (hs : τ.Simple) (a : E →* D) (s : Finset I)
    (R : Submodule (ZMod p) (U × W)) (hr : Invariant σ τ a R)
    (h0 : ∀ u w, (u,w) ∈ R → (∀ i ∈ s, b i u = 0) → w = 0)
    (hw : ∃ u w, (u,w) ∈ R ∧ w ≠ 0) :
    Nonempty (BoundedOrigin τ n) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    obtain ⟨u,w,hr,hw⟩ := hw
    exact False.elim (hw (h0 u w hr (by simp)))
  | @insert i s _ ih =>
    by_cases nonzero : ∃ u w, (u,w) ∈ R ∧ b i u = 0 ∧ w ≠ 0
    · let B := R ⊓ LinearMap.ker ((b i).comp (LinearMap.fst (ZMod p) U W))
      apply ih B
      · intro g u w k
        refine ⟨hr g u w k.1,?_⟩
        change b i (σ.act (a g) u) = 0
        rw [he,show b i u = 0 from k.2,map_zero]
      · intro u w k hk
        apply h0 u w k.1
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact k.2
        exact hk _ hj
      obtain ⟨u,w,k,hb,hw⟩ := nonzero
      exact ⟨u,w,⟨k,hb⟩,hw⟩
    apply h τ hs (f.comp a) (R.map ((b i).prodMap LinearMap.id))
    · rintro g v w ⟨⟨u,z⟩,k,hk⟩
      change (b i u,z) = (v,w) at hk
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
      refine ⟨_,hr g u z k,?_⟩
      change (b i (σ.act (a g) u),τ.act g z) = _
      rw [he]
      rfl
    · rintro w ⟨⟨u,z⟩,k,hk⟩
      change (b i u,z) = ((0 : V),w) at hk
      obtain ⟨hb,rfl⟩ := Prod.mk.inj hk
      exact not_not.mp (fun hz => nonzero ⟨u,z,k,hb,hz⟩)
    obtain ⟨u,w,k,hw⟩ := hw
    exact ⟨b i u,w,⟨(u,w),k,rfl⟩,hw⟩

theorem family {I : Type} [Finite I] (h : Sourced ρ n) (f : D →* G)
    (b : I → U →ₗ[ZMod p] V) (hb : ∀ u, (∀ i, b i u = 0) → u = 0)
    (he : ∀ i g x, b i (σ.act g x) = ρ.act (f g) (b i x)) :
    Sourced σ n := by
  classical
  let _ := Fintype.ofFinite I
  intro E W _ _ _ τ hs a R hr h0 hw
  refine select h f b he hs a Finset.univ R hr ?_ hw
  intro u w k hk
  rw [hb u (fun i => hk i (Finset.mem_univ i))] at k
  exact h0 _ k

theorem submodule (h : Sourced ρ n) (f : D →* G) (b : U →ₗ[ZMod p] V)
    (hb : Function.Injective b) (he : ∀ g x, b (σ.act g x) = ρ.act (f g) (b x)) :
    Sourced σ n :=
  h.family f (fun _ : Unit => b) (fun _ k => hb ((k ()).trans (map_zero b).symm)) (fun _ => he)

end GI.Vector.Source.Sourced
