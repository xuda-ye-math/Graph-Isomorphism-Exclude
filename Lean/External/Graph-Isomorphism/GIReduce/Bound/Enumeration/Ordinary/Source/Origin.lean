module

public import GIReduce.Bound.Ordinary.Elementary.Provenance

@[expose] public section

/-!
# Inheriting a permutation source on simple sections

An invariant linear relation from V to W with no nonzero vertical
vector presents a quotient of an invariant subspace of V. If W is
simple, a single nonzero value makes that quotient surjective. Pull
the relation back to the original permutation source to obtain a
source on exactly the same points.
-/

noncomputable section

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p n : ℕ} [Fact p.Prime] {H G E V W : Type} [Group H] [Group G] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) G V} {σ : LinearRight (ZMod p) E W}

/-- The group and the conjugation source are used only in the proof
of the bound. The source is never part of an encoded vector record. -/
structure BoundedOrigin (ρ : LinearRight (ZMod p) G V) (n : ℕ) where
  group : Type
  [inst : Group group]
  degree : ℕ
  perm : group →* Equiv.Perm (Fin degree)
  faithful : Function.Injective perm
  small : degree ≤ n
  origin : Origin group ρ

attribute [instance] BoundedOrigin.inst

def Invariant (ρ : LinearRight (ZMod p) G V) (σ : LinearRight (ZMod p) E W)
    (f : E →* G) (R : Submodule (ZMod p) (V × W)) :=
  ∀ (g : E) (v : V) (w : W), (v,w) ∈ R → (ρ.act (f g) v,σ.act g w) ∈ R

def Sourced (ρ : LinearRight (ZMod p) G V) (n : ℕ) : Prop :=
  ∀ ⦃D U : Type⦄ [Group D] [AddCommGroup U] [Module (ZMod p) U]
    (τ : LinearRight (ZMod p) D U) (_simple : τ.Simple) (f : D →* G)
    (R : Submodule (ZMod p) (V × U)), Invariant ρ τ f R →
    (∀ w, ((0 : V),w) ∈ R → w = 0) → (∃ v w, (v,w) ∈ R ∧ w ≠ 0) →
    Nonempty (BoundedOrigin τ n)

namespace Origin

variable (S : Origin H ρ) (R : Submodule (ZMod p) (V × W))

def domainOf : Subgroup H where
  carrier := {g | ∃ w : W, ∃ x : S.A, x.val = g ∧ (S.project x,w) ∈ R}
  one_mem' := ⟨0,1,rfl,by rw [S.identity]; exact R.zero_mem⟩
  mul_mem' := by
    rintro _ _ ⟨u,x,rfl,hx⟩ ⟨v,y,rfl,hy⟩
    refine ⟨u+v,x*y,rfl,?_⟩
    rw [S.mul]
    exact R.add_mem hx hy
  inv_mem' := by
    rintro _ ⟨u,x,rfl,hx⟩
    refine ⟨-u,x⁻¹,rfl,?_⟩
    rw [S.inverse]
    exact R.neg_mem hx

def valueOf (x : S.domainOf R) : W :=
  Classical.choose (show ∃ w : W, ∃ y : S.A, y.val = x.val ∧ (S.project y,w) ∈ R
    from x.property)

theorem valueOf_spec (x : S.domainOf R) :
    ∃ y : S.A, y.val = x.val ∧ (S.project y,S.valueOf R x) ∈ R :=
  Classical.choose_spec (show ∃ w : W, ∃ y : S.A, y.val = x.val ∧ (S.project y,w) ∈ R
    from x.property)

variable (h0 : ∀ w, ((0 : V),w) ∈ R → w = 0)

include h0 in
theorem valueOf_eq (x : S.domainOf R) (y : S.A) (he : y.val = x.val)
    (w : W) (hw : (S.project y,w) ∈ R) : S.valueOf R x = w := by
  obtain ⟨z,hz,hr⟩ := S.valueOf_spec R x
  rw [show z = y from Subtype.ext (hz.trans he.symm)] at hr
  apply sub_eq_zero.mp
  apply h0
  simpa only [Prod.mk_sub_mk,sub_self] using R.sub_mem hr hw

variable (f : E →* G) (hi : Invariant ρ σ f R)

include h0 hi in
theorem valueOf_realizes (a : H) (g : E)
    (ha : Realizes H ρ S.A S.project a (f g)) :
    Realizes H σ (S.domainOf R) (S.valueOf R) a g := by
  intro x
  obtain ⟨y,hy,h⟩ := S.valueOf_spec R x
  obtain ⟨z,hz,he⟩ := ha y
  have hk : (S.project z,σ.act g (S.valueOf R x)) ∈ R := by
    rw [he]
    exact hi g _ _ h
  let u : S.domainOf R := ⟨z.val,_,z,rfl,hk⟩
  exact ⟨u,hz.trans (by rw [hy]),S.valueOf_eq R h0 u z rfl _ hk⟩

def alongRelation (hs : σ.Simple) (hn : ∃ v w, (v,w) ∈ R ∧ w ≠ 0)
    (hi : Invariant ρ σ f R) (h0 : ∀ w, ((0 : V),w) ∈ R → w = 0) :
    Origin H σ where
  A := S.domainOf R
  project := S.valueOf R
  mul x y := by
    obtain ⟨a,ha,hx⟩ := S.valueOf_spec R x
    obtain ⟨b,hb,hy⟩ := S.valueOf_spec R y
    refine S.valueOf_eq R h0 (x*y) (a*b) (by rw [Subgroup.coe_mul,ha,hb]; rfl) _ ?_
    rw [S.mul]
    exact R.add_mem hx hy
  onto := by
    let B := R.map (LinearMap.snd (ZMod p) V W)
    have hB : B = ⊤ := by
      refine (hs B ?_).resolve_left ?_
      · rintro g _ ⟨_,⟨⟨v,w⟩,h,rfl⟩,rfl⟩
        exact ⟨_,hi g v w h,rfl⟩
      obtain ⟨v,w,h,hw⟩ := hn
      intro hb
      exact hw (hb.le (show w ∈ B from ⟨(v,w),h,rfl⟩))
    intro w
    obtain ⟨⟨v,z⟩,hr,hz⟩ := hB.ge (show w ∈ (⊤ : Submodule (ZMod p) W) from Submodule.mem_top)
    change z = w at hz
    subst z
    obtain ⟨y,hy⟩ := S.onto v
    rw [← hy] at hr
    let x : S.domainOf R := ⟨_,w,y,rfl,hr⟩
    exact ⟨x,S.valueOf_eq R h0 x y rfl w hr⟩
  lift g := by
    obtain ⟨a,ha,hb⟩ := S.lift (f g)
    exact ⟨a,S.valueOf_realizes R h0 f hi a g ha,
      S.valueOf_realizes R h0 f hi a⁻¹ g⁻¹ (by rw [map_inv]; exact hb)⟩

end Origin

theorem Origin.sourced (S : Origin H ρ) {a : ℕ} (π : H →* Equiv.Perm (Fin a))
    (hf : Function.Injective π) (hn : a ≤ n) : Sourced ρ n := by
  intro D U _ _ _ τ hs f R hi h0 h
  exact ⟨⟨H,a,π,hf,hn,S.alongRelation R f hs h hi h0⟩⟩

theorem Sourced.simple [Nontrivial V] (h : Sourced ρ n) (hs : ρ.Simple) :
    Nonempty (BoundedOrigin ρ n) := by
  let R := LinearMap.range ((LinearMap.id : V →ₗ[ZMod p] V).prod LinearMap.id)
  apply h ρ hs (MonoidHom.id G) R
  · rintro g u w ⟨v,hv⟩
    change (v,v) = (u,w) at hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    exact ⟨ρ.act g v,rfl⟩
  · rintro w ⟨v,hv⟩
    change (v,v) = ((0 : V),w) at hv
    exact (congrArg Prod.snd hv).symm.trans (congrArg Prod.fst hv)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact ⟨v,v,⟨v,rfl⟩,hv⟩

end GI.Vector.Source
