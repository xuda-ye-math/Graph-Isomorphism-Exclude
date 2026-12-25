module

public import GITheory.Auxiliary.SingleExponential.Components.Simple
public import Mathlib.RingTheory.Idempotents

@[expose] public section

/-!
# Simple algebra factors of a semisimple coefficient ring

The identity in a corner is its label. The same projection gives
the algebra structure on each factor and the coordinate map of the
canonical product decomposition.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.FiniteAlgebra

variable {A : Type*} [Ring A]

theorem cutMul (e : A) (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e)
    (x y : A) : (x * e) * (y * e) = (x * y) * e := by
  rw [mul_assoc, ← mul_assoc e y e, hc y, mul_assoc y e e, he.eq, ← mul_assoc]

theorem cutFixed (e : A) (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e)
    (x : A) : e * x * e = x * e := by
  rw [hc x, mul_assoc, he.eq]

theorem cutComm (e c : A) (hc : ∀ a : A, c * a = a * c)
    (x : A) (hl : e * x = x) (hr : x * e = x) : c * e * x = x * (c * e) := by
  rw [mul_assoc, hl, hc x, hc e, ← mul_assoc, hr]

private theorem completeSum {ι : Type*} [Fintype ι] (a : ι → A)
    (hi : ∀ i, IsIdempotentElem (a i))
    (ho : ∀ i j, i ≠ j → a i * a j = 0)
    (l : List ι) (hl : (l.map a).sum = 1) : ∑ i, a i = 1 := by
  have hmul : ∀ j, (∑ i, a i) * a j = a j := by
    intro j
    rw [Finset.sum_mul,
      Finset.sum_eq_single j (fun i _ hij => ho i j hij) (fun hj => absurd (Finset.mem_univ j) hj),
      (hi j).eq]
  have hlist : ∀ m : List ι, (∑ i, a i) * (m.map a).sum = (m.map a).sum := by
    intro m
    induction m with
    | nil => rw [List.map_nil, List.sum_nil, mul_zero]
    | cons j m ih => rw [List.map_cons, List.sum_cons, mul_add, hmul j, ih]
  have h := hlist l
  rw [hl, mul_one] at h
  exact h

abbrev Corner (i : Label A) := i.property.1.Corner

instance cornerNontrivial (i : Label A) : Nontrivial (Corner i) :=
  ⟨⟨1,0,fun h => i.property.2.2.1 (congrArg Subtype.val h)⟩⟩

instance cornerFinite [Finite A] (i : Label A) : Finite (Corner i) :=
  Finite.of_injective (fun x : Corner i => x.val) Subtype.val_injective

def cornerProjection (i : Label A) : A →+* Corner i where
  toFun x := ⟨x * i.val,x,cutFixed _ i.property.1 i.property.2.1 x⟩
  map_one' := Subtype.ext (one_mul _)
  map_mul' x y := Subtype.ext (cutMul _ i.property.1 i.property.2.1 x y).symm
  map_zero' := Subtype.ext (zero_mul _)
  map_add' x y := Subtype.ext (add_mul x y _)

theorem cornerProjection_onto (i : Label A) : Function.Surjective (cornerProjection i) :=
  fun x => ⟨x.val,Subtype.ext ((Subsemigroup.mem_corner_iff i.property.1).mp x.property).2⟩

instance cornerSimple [IsSemisimpleRing A] (i : Label A) : IsSimpleRing (Corner i) :=
  simple_image (cornerProjection i) (cornerProjection_onto i) i (Subtype.ext i.property.1.eq)

variable (F : Type*) [Field F] [Algebra F A]

instance cornerAlgebra (i : Label A) : Algebra F (Corner i) :=
  ((cornerProjection i).comp (algebraMap F A)).toAlgebra' fun c x =>
    let h := (Subsemigroup.mem_corner_iff i.property.1).mp x.property
    Subtype.ext (cutComm _ _ (Algebra.commutes c) _ h.1 h.2)

def project (i : Label A) : A →ₐ[F] Corner i where
  toRingHom := cornerProjection i
  commutes' _ := rfl

theorem project_apply (i : Label A) (x : A) : (project F i x).val = x * i.val := rfl

theorem project_surjective (i : Label A) : Function.Surjective (project F i) :=
  cornerProjection_onto i

theorem project_idem (i : Label A) : project F i i.val = 1 :=
  Subtype.ext i.property.1.eq

theorem project_central (i : Label A) (x : A) :
    (project F i x).val = i.val * x := (i.property.2.1 x).symm

section Product

variable [Finite A]

theorem total [Fintype (Label A)] :
    CompleteOrthogonalIdempotents (fun i : Label A => i.val) := by
  obtain ⟨l,hl⟩ := label_sum (1 : A) (by exact one_mul _) (by simp)
  exact ⟨⟨fun i => i.property.1,fun _ _ h => label_mul_eq_zero h⟩,
    completeSum _ (fun i => i.property.1) (fun _ _ h => label_mul_eq_zero h) l hl⟩

def products : A ≃+* ((i : Label A) → Corner i) := by
  letI := Fintype.ofFinite (Label A)
  exact total.ringEquivOfIsMulCentral fun i =>
    Semigroup.mem_center_iff.mpr fun x => (i.property.2.1 x).symm

theorem products_apply (x : A) (i : Label A) :
    products x i = cornerProjection i x :=
  Subtype.ext (cutFixed _ i.property.1 i.property.2.1 x)

def cornerEquiv : A ≃ₐ[F] ((i : Label A) → Corner i) :=
  AlgEquiv.ofRingEquiv (f := products) fun _ => funext fun _ => products_apply (A := A) _ _

theorem cornerEquiv_apply (x : A) (i : Label A) :
    cornerEquiv F x i = project F i x := products_apply x i

end Product

end GI.Auxiliary.SingleExponential.Components
