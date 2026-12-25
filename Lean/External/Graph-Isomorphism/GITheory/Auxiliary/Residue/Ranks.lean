module

public import GITheory.Auxiliary.Residue.Multiplicity
public import GITheory.Algebra.Finite.Intertwiners

@[expose] public section

/-!
# A numerical test for simultaneous implementation

For each primitive central idempotent compare the ranks of the two
operators. This test is equivalent to a simultaneous invertible
intertwiner when the acting ring is semisimple.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F : Type*} [Field F]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
variable {A : Type*} [Ring A] [Algebra F A]

def weight (u : End F W) := finrank F u.range

theorem fixed_card [Module.Finite F W] (u : End F W) (hu : IsIdempotentElem u) :
    Nat.card {v : W // u v = v} = Nat.card F ^ weight u := by
  unfold weight
  rw [← Module.natCard_eq_pow_finrank]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun x => ⟨fun hx => ⟨x,hx⟩,?_⟩
  rintro ⟨y,rfl⟩
  exact LinearMap.congr_fun hu.eq y

theorem weight_eq [Finite F] [Module.Finite F W] [Module.Finite F X]
    {f : W →ₗ[F] X} (hf : Function.Bijective f) {u : End F W} {v : End F X}
    (hu : IsIdempotentElem u) (hv : IsIdempotentElem v) (h : ∀ x, f (u x) = v (f x)) :
    weight u = weight v := by
  rw [← Nat.pow_right_inj (Finite.one_lt_card (α := F)),← fixed_card u hu,← fixed_card v hv]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.ofBijective f hf) fun x => ?_
  change u x = x ↔ v (f x) = f x
  rw [← h,hf.injective.eq_iff]

def Colors (r : A →ₐ[F] End F W) (t : A →ₐ[F] End F X) : Prop :=
  ∀ e : Label A, weight (r e.val) = weight (t e.val)

theorem scalar (r : A →ₐ[F] End F W) (a : F) (x : W) :
    r (algebraMap F A a) x = a • x := by
  rw [r.commutes]
  rfl

variable [Finite A] [Finite W] [Finite X] [IsSemisimpleRing A]

theorem isomorphic (r : A →ₐ[F] End F W) (t : A →ₐ[F] End F X) (hc : Colors r t) :
    ∃ f, Intertwiner.Valid (⇑r) (⇑t) f := by
  let := Module.compHom W r.toRingHom
  let := Module.compHom X t.toRingHom
  have hu (e : Label A) : Parts.count e W = Parts.count e X := by
    change Nat.card {x : W // r e.val x = x} = Nat.card {x : X // t e.val x = x}
    rw [fixed_card _ (e.property.1.map r),fixed_card _ (e.property.1.map t),hc e]
  obtain ⟨f⟩ := Parts.classify hu
  have hm (a : A) (x : W) : f (r a x) = t a (f x) := f.map_smul a x
  let l : W →ₗ[F] X :=
    { toFun := f
      map_add' := map_add f
      map_smul' a x := by
        simpa only [scalar,RingHom.id_apply] using hm (algebraMap F A a) x }
  exact ⟨l,f.bijective,hm⟩

end GI.Auxiliary.Residue
