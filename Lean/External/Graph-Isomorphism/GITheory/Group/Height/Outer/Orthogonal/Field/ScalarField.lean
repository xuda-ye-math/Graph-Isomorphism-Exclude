module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

/-!
# Detecting semilinearity from scalar conjugation

The scalars acting as scalars after transport by an additive equivalence
form a subfield. If it contains all fourth powers and the field has more
than sixteen elements, a generator of the unit group rules out a proper
subfield. Squares always suffice by the difference of squares identity.
-/

namespace GI.Height.OuterBudget.Quad

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

theorem full_of_fourth [Finite F] (K : Subfield F) (hs : 16 < Nat.card F)
    (h : ∀ x : F, x^4 ∈ K) : ∀ x : F, x ∈ K := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  let v : K := ⟨c.val^4,h _⟩
  have hv : v ≠ 0 := fun he => pow_ne_zero 4 c.ne_zero (congrArg Subtype.val he)
  let _ := Fintype.ofFinite K
  have he : c ^ (4 * (Nat.card K - 1)) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,pow_mul,Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one v hv)
  have hk := Finite.one_lt_card (α := K)
  have hb := orderOf_le_of_pow_eq_one (by omega : 0 < 4 * (Nat.card K - 1)) he
  rw [hc,Nat.card_units] at hb
  intro x
  by_contra hx
  let f (p : K × K) : F := (p.1 : F) + (p.2 : F) * x
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ hab
    change (a : F) + (b : F) * x = (a' : F) + (b' : F) * x at hab
    have hbb : (b : F) = b' := by
      by_contra hn
      have hxe : x = ((a' : F) - a) / ((b : F) - b') := by
        apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
        linear_combination hab
      exact hx (hxe.symm ▸ K.div_mem (K.sub_mem a'.property a.property)
        (K.sub_mem b.property b'.property))
    rw [hbb] at hab
    exact Prod.ext (Subtype.ext (add_right_cancel hab)) (Subtype.ext hbb)
  have ht := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at ht
  have hu : 4 < Nat.card K := by omega
  have hw := Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < Nat.card K)
  omega

variable [Nontrivial Z]

def scalarField (F : Type*) [Field F] [Module F Z] (A : Z ≃+ Z) : Subfield F where
  carrier := {c | ∃ d : F, ∀ x, A (c • x) = d • A x}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun x => by rw [add_smul,map_add,hc,hd,add_smul]⟩
  neg_mem' := by
    rintro a ⟨c,hc⟩
    exact ⟨-c,fun x => by rw [neg_smul,map_neg,hc,neg_smul]⟩
  mul_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,fun x => by rw [mul_smul,hc,hd,mul_smul]⟩
  inv_mem' := by
    rintro a ⟨c,hc⟩
    by_cases ha : a = 0
    · exact ⟨0,by simp [ha]⟩
    have hn : c ≠ 0 := by
      obtain ⟨x,hx⟩ := exists_ne (0 : Z)
      intro h0
      exact (map_ne_zero_iff _ A.injective).mpr (smul_ne_zero ha hx)
        ((hc x).trans (by rw [h0,zero_smul]))
    refine ⟨c⁻¹,fun x => ?_⟩
    rw [eq_inv_smul_iff₀ hn,← hc,smul_inv_smul₀ ha]

theorem field_of_all_scalars [Finite F] (A : Z ≃+ Z) (h : ∀ c : F, c ∈ scalarField F A) :
    ∃ σ : RingAut F, ∀ c : F, ∀ x : Z, A (c • x) = σ c • A x := by
  choose f hf using show ∀ c : F, ∃ d : F, ∀ x : Z, A (c • x) = d • A x from h
  obtain ⟨v,hv⟩ := exists_ne (0 : Z)
  have hk := smul_left_injective F ((map_ne_zero_iff _ A.injective).mpr hv)
  have hi : Function.Injective f := by
    intro c d he
    apply smul_left_injective F hv
    exact A.injective ((hf c v).trans ((congrArg (· • A v) he).trans (hf d v).symm))
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
            map_add' := ?_
            map_mul' := ?_ },hf⟩
  · intro c d
    apply hk
    change f (c*d) • A v = (f c * f d) • A v
    rw [← hf,mul_smul,hf,hf,mul_smul]
  intro c d
  apply hk
  change f (c+d) • A v = (f c + f d) • A v
  rw [← hf,add_smul,map_add,hf,hf,add_smul]

end GI.Height.OuterBudget.Quad
