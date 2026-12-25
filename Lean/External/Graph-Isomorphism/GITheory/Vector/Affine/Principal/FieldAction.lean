module

public import GITheory.Algebra.Finite.Nonunit.Commutant

@[expose] public section

/-!
# A normalized field and its pointwise stabilizer

The ambient endomorphism field is the centralizer of the action.
The action on a larger normalized subalgebra is given by conjugation.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

def intertwiners (H : Subgroup G) :=
  Subalgebra.centralizer F (Set.range fun g : H => ρ.act g.val)

theorem intertwines_iff (H : Subgroup G) (T : End F V) :
    T ∈ ρ.intertwiners H ↔ ∀ g ∈ H, ρ.act g * T = T * ρ.act g := by
  rw [intertwiners,Subalgebra.mem_centralizer_iff]
  refine ⟨fun h g hg => h _ (Set.mem_range_self (⟨g,hg⟩ : H)),?_⟩
  rintro h _ ⟨g,rfl⟩
  exact h g.val g.property

theorem conjugate_fixed (g : G) (T : End F V) :
    ρ.onEnd.act g T = T ↔ ρ.act g * T = T * ρ.act g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have he : ρ.act g (T (ρ.act g⁻¹ (ρ.act g v))) = T (ρ.act g v) :=
      LinearMap.congr_fun h (ρ.act g v)
    rwa [show ρ.act g⁻¹ (ρ.act g v) = v from ρ.vectors.act_inv v g] at he
  · intro h
    apply LinearMap.ext
    intro v
    change (ρ.act g * T) (ρ.act g⁻¹ v) = T v
    rw [h,mul_apply_eq_comp,show ρ.act g (ρ.act g⁻¹ v) = v from ρ.vectors.inv_act v g]

theorem intertwiners_iff (H : Subgroup G) (T : End F V) :
    T ∈ ρ.intertwiners H ↔ ∀ g ∈ H, ρ.onEnd.act g T = T := by
  simp only [intertwines_iff,conjugate_fixed]

theorem commutant_eq {n : ℕ} (b : Basis (Fin n) F ρ.operators) :
    ρ.commutant b = ρ.intertwiners ⊤ := by
  ext T
  rw [ρ.intertwines_iff]
  constructor
  · intro ht g _
    exact ρ.commutant_commutes b ⟨T,ht⟩ ⟨_,ρ.act_mem g⟩
  · intro ht
    have hc : ρ.operators ≤ Subalgebra.centralizer F {T} := by
      apply Algebra.adjoin_le
      rintro _ ⟨g,rfl⟩
      apply (Subalgebra.mem_centralizer_iff F).mpr
      rintro _ rfl
      exact (ht g (Subgroup.mem_top _)).symm
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ ⟨i,rfl⟩
    exact ((Subalgebra.mem_centralizer_iff F).mp (hc (b i).property) T rfl).symm

variable {D : Subalgebra F (End F V)} (hd : ρ.Normalizes D)

def fieldAction : G →* (D ≃ₐ[F] D) where
  toFun g := ρ.onAlgebra hd g⁻¹
  map_one' := by
    rw [inv_one]
    exact AlgEquiv.ext fun T => Subtype.ext (ρ.onEnd.act_one T.val)
  map_mul' g h := by
    rw [mul_inv_rev]
    exact AlgEquiv.ext fun T => Subtype.ext (ρ.onEnd.act_mul h⁻¹ g⁻¹ T.val)

theorem fieldAction_apply (g : G) (T : D) :
    (ρ.fieldAction hd g T).val = ρ.onEnd.act g⁻¹ T.val := rfl

theorem fieldAction_ker (g : G) :
    g ∈ (ρ.fieldAction hd).ker ↔ ∀ T ∈ D, ρ.onEnd.act g T = T := by
  rw [← Subgroup.inv_mem_iff,MonoidHom.mem_ker]
  constructor
  · intro h T ht
    have he := ρ.fieldAction_apply hd g⁻¹ ⟨T,ht⟩
    rw [h,AlgEquiv.one_apply,inv_inv] at he
    exact he.symm
  · intro h
    apply AlgEquiv.ext
    intro T
    apply Subtype.ext
    rw [ρ.fieldAction_apply,inv_inv,h T.val T.property,AlgEquiv.one_apply]

end GI.FiniteAlgebra.LinearRight
