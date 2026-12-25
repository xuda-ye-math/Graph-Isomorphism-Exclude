module

public import GITheory.Vector.Affine.Pointwise

@[expose] public section

/-!
# Commuting affine images force a principal restriction

The subgroups need only commute after passing to the affine
image. The map on the first subgroup is fixed modulo the range
of the principal map for the second action. The range is
invariant, so the fixed-vector calculation applies.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (f : G → V)

def CommuteOn (A B : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B,
    (∀ v, ρ.act b (ρ.act a v) = ρ.act a (ρ.act b v)) ∧ f (a*b) = f (b*a)

def principalMap (A : Subgroup G) : V →ₗ[F] (A → V) :=
  LinearMap.pi fun a => ρ.act a.val - LinearMap.id

variable {ρ f} {A B : Subgroup G}

theorem CommuteOn.stable (h : CommuteOn ρ f A B) :
    StableOn (pointwise ρ A) B (principalMap ρ A).range := by
  rintro b hb _ ⟨v,rfl⟩
  refine ⟨ρ.act b v,?_⟩
  funext a
  change ρ.act a.val (ρ.act b v) - ρ.act b v = ρ.act b (ρ.act a.val v - v)
  rw [map_sub,(h _ a.property _ hb).1 v]

theorem commuting [Finite V] [Finite A] (hc : ρ.Cocycle f)
    (h : CommuteOn ρ f A B) (hs : Semisimple ρ B) (hn : NoFixed ρ B) :
    PrincipalOn ρ f A := by
  have hm : (fun a : A => f a.val) ∈ (principalMap ρ A).range := by
    apply hs.pointwise.fixed_mod hn.pointwise h.stable
    intro b hb
    refine ⟨f b,?_⟩
    funext a
    change ρ.act a.val (f b) - f b = ρ.act b (f a.val) - f a.val
    have he := (h a.val a.property b hb).2
    rw [hc,hc] at he
    exact sub_eq_sub_iff_add_eq_add.mpr he.symm
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,fun a ha => congrFun hv ⟨a,ha⟩⟩

theorem noncommuting [Finite V] [Finite G] [A.Normal] (hc : ρ.Cocycle f)
    (h : ¬ Principal ρ f) (ha : NoFixed ρ A)
    (hs : Semisimple ρ B) (hb : NoFixed ρ B) :
    ¬ CommuteOn ρ f A B :=
  fun e => h (normal ρ f hc A ha (commuting hc e hs hb))

end GI.Vector.Affine
