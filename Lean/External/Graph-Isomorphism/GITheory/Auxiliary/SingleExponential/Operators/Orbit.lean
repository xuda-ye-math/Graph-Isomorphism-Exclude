module

public import GITheory.Auxiliary.SingleExponential.Operators.Corner
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Dimension bounds for an orbit of operators

The action is given only on the first algebra. In particular the second
algebra need not be preserved by it. A subgroup bound transfers to the
whole orbit at a cost of the subgroup index.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module Submodule

variable {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A]
    (ρ : G →* A ≃ₐ[F] A) (z : A)

def orbit : Submodule F A := span F (Set.range fun g => ρ g z)

theorem mem_orbit (g : G) : ρ g z ∈ orbit ρ z := subset_span ⟨g,rfl⟩

theorem self : z ∈ orbit ρ z := by simpa using mem_orbit ρ z 1

theorem orbit_le {U : Submodule F A} (h : ∀ g, ρ g z ∈ U) : orbit ρ z ≤ U :=
  span_le.mpr (by rintro _ ⟨g,rfl⟩; exact h g)

theorem stable (g : G) (x : A) (hx : x ∈ orbit ρ z) : ρ g x ∈ orbit ρ z := by
  have h : orbit ρ z ≤ (orbit ρ z).comap (ρ g).toLinearMap := by
    apply orbit_le
    intro t
    change ρ g (ρ t z) ∈ orbit ρ z
    rw [← AlgEquiv.mul_apply, ← map_mul]
    exact mem_orbit _ _ _
  exact h hx

def test : Submodule F A := orbit ρ z ⊔ F ∙ (1 : A)

theorem unit : 1 ∈ test ρ z := mem_sup_right (mem_span_singleton_self _)

theorem seed : z ∈ test ρ z := mem_sup_left (self ρ z)

theorem invariant (g : G) (x : A) (hx : x ∈ test ρ z) : ρ g x ∈ test ρ z := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
  rw [map_add,map_smul,map_one]
  exact add_mem (mem_sup_left (stable ρ z g _ hu)) ((test ρ z).smul_mem a (unit ρ z))

variable [Finite A]

theorem test_rank : finrank F (test ρ z) ≤ finrank F (orbit ρ z) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (orbit ρ z) (F ∙ (1 : A))
  have hs : finrank F (F ∙ (1 : A)) ≤ 1 := by
    simpa using (finrank_span_le_card (R := F) ({1} : Set A))
  unfold test
  omega

theorem rank_range {I : Type*} [Finite I] (v : I → A)
    (h : ∀ g, ρ g z ∈ span F (Set.range v)) :
    finrank F (orbit ρ z) ≤ Nat.card I := by
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact (Submodule.finrank_mono (orbit_le ρ z h)).trans (finrank_range_le_card (R := F) v)

omit [Finite A] in
private theorem via_basis {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    (f : V →ₗ[F] A) {U : Submodule F A} (x : V)
    (h : ∀ j, f (Module.finBasis F V j) ∈ U) : f x ∈ U := by
  have e : span F (Set.range (Module.finBasis F V)) ≤ U.comap f :=
    span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
  rw [Module.Basis.span_eq] at e
  exact e (Submodule.mem_top (x := x))

theorem cover {I : Type*} [Finite I] (U : I → Submodule F A) {n : ℕ}
    (h : ∀ g, ∃ i, ρ g z ∈ U i) (hn : ∀ i, finrank F (U i) ≤ n) :
    finrank F (orbit ρ z) ≤ Nat.card I * n := by
  let _ := Fintype.ofFinite I
  let v := fun j : Σ i, Fin (finrank F (U i)) => (Module.finBasis F (U j.1) j.2).val
  apply le_trans (b := Nat.card (Σ i, Fin (finrank F (U i))))
  · apply rank_range ρ z v
    intro g
    obtain ⟨i,hi⟩ := h g
    exact via_basis (U i).subtype ⟨_,hi⟩ fun j => subset_span ⟨⟨i,j⟩,rfl⟩
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun i _ => (Nat.card_fin _).trans_le (hn i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem bimodule (J : Subalgebra F A)
    (h : ∀ g, ∃ b c : J, ρ g z = b.val * z * c.val) :
    finrank F (orbit ρ z) ≤ finrank F J ^ 2 := by
  let b := Module.finBasis F J
  let v := fun p : Fin (finrank F J) × Fin (finrank F J) => (b p.1).val * z * (b p.2).val
  have bound : ∀ g, ρ g z ∈ span F (Set.range v) := by
    intro g
    obtain ⟨x,y,e⟩ := h g
    rw [e]
    let f := (LinearMap.mulRight F y.val).comp ((LinearMap.mulRight F z).comp J.val.toLinearMap)
    apply via_basis f x
    intro i
    exact via_basis ((LinearMap.mulLeft F ((b i).val * z)).comp J.val.toLinearMap) y
      fun j => subset_span ⟨(i,j),rfl⟩
  simpa [pow_two] using rank_range ρ z v bound

theorem restrict [Finite G] (K : Subgroup G) :
    finrank F (orbit ρ z) ≤ K.index * finrank F (orbit (ρ.comp K.subtype) z) := by
  let U := orbit (ρ.comp K.subtype) z
  let f := fun i : G ⧸ K => (ρ i.out).toLinearMap.comp U.subtype
  rw [Subgroup.index_eq_card]
  apply cover ρ z (fun i => (f i).range) _ (fun i => LinearMap.finrank_range_le _)
  intro g
  let i : G ⧸ K := QuotientGroup.mk g
  have h : i.out⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq i)
  refine ⟨i, ⟨_, mem_orbit (ρ.comp K.subtype) z ⟨_,h⟩⟩,?_⟩
  change ρ i.out (ρ (i.out⁻¹ * g) z) = ρ g z
  rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel_left]

end GI.Auxiliary.SingleExponential.Operators.Escape
