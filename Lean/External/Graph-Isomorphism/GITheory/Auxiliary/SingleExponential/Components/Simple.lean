module
public import Mathlib.RingTheory.SimpleRing.Congr

public import GITheory.Auxiliary.SingleExponential.Components.Space
public import GITheory.Auxiliary.Residue.Center

@[expose] public section

/-!
# Simplicity of the two effective one-sided coefficient algebras

In a surjective representation of a semisimple ring, a primitive
central idempotent acting as the identity forces a simple image. This
applies before any choice of matrix coordinates, also on the opposite
ring used for the left coefficients.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.FiniteAlgebra GI.Auxiliary.Residue MulOpposite GI.Position.Batches

theorem simple_image {A B : Type*} [Ring A] [Ring B] [IsSemisimpleRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f) (e : Label A) (he : f e.val = 1) :
    IsSimpleRing B := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance,?_⟩
  intro I hi
  obtain ⟨c,hc,central,mem⟩ := Parts.central_ideal (I.comap f)
  have h := IsIdempotentElem.mul_of_commute
    (show Commute c e.val from central e.val) hc e.property.1
  have commute (x : A) : c*e.val*x = x*(c*e.val) := by
    rw [mul_assoc,e.property.2.1,← mul_assoc,central x,mul_assoc]
  rcases e.property.2.2.2 _ h commute (by rw [mul_assoc,e.property.1.eq]) with hz|ht
  · left
    have z : f c = 0 := by
      simpa only [map_mul,he,mul_one,map_zero] using congrArg f hz
    apply bot_unique
    rintro y hy
    obtain ⟨x,rfl⟩ := hf y
    have hx := congrArg f ((mem x).mp hy)
    rw [map_mul,z,mul_zero] at hx
    exact hx.symm
  · right
    have hm : f e.val ∈ I := (mem e.val).mpr ((central _).symm.trans ht)
    exact (Ideal.eq_top_iff_one I).mpr (he ▸ hm)

def oppositeLabel {A : Type*} [Ring A] (e : Label A) : Label Aᵐᵒᵖ := by
  refine ⟨op e.val,unop_injective e.property.1.eq,
    fun x => unop_injective (e.property.2.1 x.unop).symm,
    fun h => e.property.2.2.1 (congrArg unop h),?_⟩
  intro b hb hc he
  have comm (x : A) : b.unop * x = x * b.unop := (congrArg unop (hc (op x))).symm
  have eq : b.unop * e.val = b.unop := (comm e.val).trans (congrArg unop he)
  exact (e.property.2.2.2 b.unop (congrArg unop hb.eq) comm eq).imp
    (fun h => unop_injective h) (fun h => unop_injective h)

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W}

abbrev simpleRows {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (C : Subalgebra K (RowEnd K M)) := IsSimpleRing C

private theorem simple_sub {A M : Type*} [Ring A] [IsSemisimpleRing A]
    [AddCommGroup M] [Module F M] [Nontrivial M] (C : Subalgebra F (RowEnd F M))
    (f : A →+* C) (hf : Function.Surjective f) (e : Label A) (he : f e.val = 1) :
    simpleRows C := simple_image f hf e he

namespace Fixed

variable (h : Fixed P R V U L)

theorem simple_right [IsSemisimpleRing P.coeff] [Nontrivial U] (e : P.Center)
    (he : ∀ x ∈ U, x * e.val.val = x) : simpleRows h.rightAct.range := by
  apply simple_sub h.rightAct.range h.rightAct.rangeRestrict.toRingHom h.rightAct.rangeRestrict_surjective e
  exact Subtype.ext (row_ext fun x => Subtype.ext (he _ x.property))

theorem simple_left [IsSemisimpleRing R.coeff] [Nontrivial L] (f : R.Center)
    (hf : ∀ x ∈ L, f.val.val * x = x) : simpleRows h.leftAct.range := by
  apply simple_sub h.leftAct.range h.leftAct.rangeRestrict.toRingHom h.leftAct.rangeRestrict_surjective
    (oppositeLabel f)
  exact Subtype.ext (row_ext fun x => Subtype.ext (hf _ x.property))

end Fixed

theorem columns_nontrivial (P : Family F G W) (e : P.Center) :
    Nontrivial (columns P e) := by
  let u : columns P e := ⟨e.val.val,congrArg Subtype.val e.property.1.eq⟩
  exact ⟨u,0,fun hu => e.property.2.2.1 (Subtype.ext (congrArg (fun t : columns P e => t.val) hu))⟩

theorem rows_nontrivial (R : Family F G W) (f : R.Center) :
    Nontrivial (rows R f) := by
  let u : rows R f := ⟨f.val.val,congrArg Subtype.val f.property.1.eq⟩
  exact ⟨u,0,fun hu => f.property.2.2.1 (Subtype.ext (congrArg (fun t : rows R f => t.val) hu))⟩

variable [Finite W] (h : Invariant P R V) (z : Address P R)
    (K : Subgroup G) (hk : K ≤ (motion P R).stabilizer z)

theorem Invariant.right_simple [IsSemisimpleRing P.coeff] :
    simpleRows (h.fixed z K hk).rightAct.range := by
  let : Nontrivial (columns P z.2) := columns_nontrivial P _
  let : IsSemisimpleRing (P.reindex K.subtype).coeff := inferInstanceAs (IsSemisimpleRing P.coeff)
  exact (h.fixed z K hk).simple_right z.2 (fun _ hx => hx)

theorem Invariant.left_simple [IsSemisimpleRing R.coeff] :
    simpleRows (h.fixed z K hk).leftAct.range := by
  let : Nontrivial (rows R z.1) := rows_nontrivial R _
  let : IsSemisimpleRing (R.reindex K.subtype).coeff := inferInstanceAs (IsSemisimpleRing R.coeff)
  exact (h.fixed z K hk).simple_left z.1 (fun _ hx => hx)

end GI.Auxiliary.SingleExponential.Components
