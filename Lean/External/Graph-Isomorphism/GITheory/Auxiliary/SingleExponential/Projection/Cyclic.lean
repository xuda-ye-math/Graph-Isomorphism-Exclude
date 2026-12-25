module

public import GITheory.Auxiliary.SingleExponential.Projection.Joint

@[expose] public section

/-!
# A test for strict descent using one cyclic space

Suppose two commuting sets of operators both generate the whole
space from x. Each endomorphism centralizing both sets belongs to
the first generated algebra. Any two such endomorphisms commute.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {D E : Subalgebra F (RowEnd F V)} {x : V} {a b : RowEnd F V}

theorem determined (he : space E x = ⊤) (ha : ∀ u ∈ E, u*a = a*u)
    (hb : ∀ u ∈ E, u*b = b*u) (h : a.unop x = b.unop x) :
    a = b := by
  apply row_ext
  intro y
  obtain ⟨u,hu,rfl⟩ := Projection.mem.mp (show y ∈ space E x by rw [he]; trivial)
  rw [← row_mul,← row_mul,ha u hu,hb u hu,row_mul,row_mul,h]

theorem belongs (hd : space D x = ⊤) (he : space E x = ⊤)
    (hc : Cross (F := F) (V := V) D E) (ha : ∀ u ∈ E, u*a = a*u) : a ∈ D := by
  obtain ⟨u,hu,eq⟩ := Projection.mem.mp (show a.unop x ∈ space D x by rw [hd]; trivial)
  rw [← determined he (fun z hz => hc.symm z hz u hu) ha eq]
  exact hu

variable {G : Type*} [Group G] {A : Type*} [Ring A] [Algebra F A]
    [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    (C : Context F G V A) {H : Subgroup G} (L : Lifts (C.action.comap H.subtype))
    {g : G}

theorem centralizes
    (h : ∀ (z : H) (x : V), C.action.act g (C.action.act z.val x) =
      C.action.act z.val (C.action.act g x))
    (u : RowEnd F V)
    (hu : u ∈ generated (L.side A (C.pull H.subtype).commutes).operators ⊤) :
    u*(rowUnit (C.action.act g)).val = (rowUnit (C.action.act g)).val*u := by
  let a := (rowUnit (C.action.act g)).val
  have hc : ∀ b ∈ image F A V, b*a = a*b := by
    rintro _ ⟨b,rfl⟩
    exact row_ext fun x => C.commutes g x b
  have hL (t : L.group) : (L.action t).val*a = a*(L.action t).val := by
    obtain ⟨d,hd⟩ := L.coherent t
    refine row_ext fun x => ?_
    change C.action.act g (push x (L.action t)) = push (C.action.act g x) (L.action t)
    rw [hd,hd,map_smul]
    exact congrArg ((d : F) • ·) (h (L.label t) x)
  have cross : Cross {a} (L.side A (C.pull H.subtype).commutes).operators := by
    rintro _ rfl b (hb|⟨⟨t,v⟩,rfl⟩)
    · exact (hc _ hb).symm
    change a*((L.action t).val*(extend v).val) = (L.action t).val*(extend v).val*a
    rw [← mul_assoc,← hL,mul_assoc,← hc _ (extend_mem v),mul_assoc]
  exact (cross.right ⊤).symm u hu a rfl

end GI.Auxiliary.SingleExponential.Model
