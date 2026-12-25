module

public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Projector
public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Transfer

@[expose] public section

/-!
# Correcting a supplied algebra equivalence

Equal-dimensional ideals admit a match obtained from two projectors in
the same algebra. The correction is expressed in the basis at the source,
so both comparison units and their products have local coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open GI.FiniteAlgebra Module

section

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (d : Hand) (σ : B ≃ₐ[F] A) (I : Submodule F A) (J : Submodule F B)

theorem Maps.rank (h : Maps I J σ) : finrank F J = finrank F I := by
  have e : J.map σ.toLinearEquiv.toLinearMap = I := by
    ext a
    obtain ⟨w,rfl⟩ := σ.surjective a
    rw [← h]
    constructor
    · rintro ⟨v,hv,hvw⟩
      exact σ.injective hvw ▸ hv
    · exact fun hw => ⟨w,hw,rfl⟩
  exact (σ.toLinearEquiv.submoduleMap J).finrank_eq.trans (by rw [e])

theorem fixed_rank (a : B) : finrank F (fixed F d (σ a)) = finrank F (fixed F d a) :=
  (Maps.rank σ _ _ (Maps.projector (d := d) rfl rfl rfl)).symm

end

variable {F A : Type} [Field F] [DecidableEq F] [Ring A] [Algebra F A]
    [Finite A] [IsSimpleRing A] [IsSemisimpleRing A] {n : ℕ}
    (b : Basis (Fin n) F A) (d : Hand) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : finrank F (fixed F d e) = finrank F (fixed F d f))

def bridge : Aˣ :=
  let := b.equivFun.injective.decidableEq
  compare (Coordinates.fromBasis b) d he hf h

theorem bridge_eq : (bridge b d he hf h).val * e = f * (bridge b d he hf h).val := by
  let := b.equivFun.injective.decidableEq
  exact intertwines (Coordinates.fromBasis b) d he hf h

variable {B : Type} [Ring B] [Algebra F B] [Finite B] [IsSemisimpleRing B]
    (σ : B ≃ₐ[F] A) (I : Submodule F A) (J : Submodule F B)
    (s : stable d I) (t : stable d J) {m k : ℕ}
    (x : Basis (Fin m) F I) (y : Basis (Fin k) F J) (r : finrank F J = finrank F I)

omit [Finite A] [IsSimpleRing A] [IsSemisimpleRing A] in
theorem transported_idem : IsIdempotentElem (σ (projection d J t y).val) := by
  rw [IsIdempotentElem,← map_mul]
  exact congrArg σ (projection_idem d J t y)

omit [IsSimpleRing A] in
include r in
theorem transported_rank :
    finrank F (fixed F d (σ (projection d J t y).val)) =
      finrank F (fixed F d (projection d I s x).val) := by
  rw [fixed_rank,projection_fixed,projection_fixed,r]

def transport : Aˣ :=
  bridge b d (transported_idem d σ J t y) (projection_idem d I s x)
    (transported_rank d σ I J s t x y r)

theorem transport_maps : Maps I J (carry σ (transport b d σ I J s t x y r)) :=
  Maps.via_unit (projection_fixed d J t y) (projection_fixed d I s x)
    (bridge_eq b d _ _ _)

end GI.Auxiliary.SingleExponential.Components.Ideals
