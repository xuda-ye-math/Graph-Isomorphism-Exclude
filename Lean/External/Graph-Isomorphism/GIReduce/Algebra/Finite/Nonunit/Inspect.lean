module

public import GIReduce.Algebra.Finite.Nonunit.Rows
public import GIReduce.Algebra.Finite.Selection.Labels
public import GIReduce.Algebra.Finite.Scalar.Carries

@[expose] public section

/-!
# Testing the commutative subalgebra

The p-th power kernel detects a nonzero nilpotent. Otherwise primitive
idempotents split the reduced algebra. Either obstruction stays singular
in the ambient algebra, even without semisimplicity.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module Solvable

inductive Result (B : Type*) [Ring B]
  | field (h : IsField B)
  | found (x : B) (hne : x ≠ 0) (hnu : ¬IsUnit x)

variable {B A : Type*} [Ring B] [Nontrivial B] {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) B] [CommRing A] [Finite A] [Nontrivial A] [Algebra (ZMod p) A]
  (φ : A →ₐ[ZMod p] B) (hφ : Function.Injective φ) (d : Coordinates (ZMod p) A)

omit [Nontrivial B] [Finite A] [Nontrivial A] in
include hφ in
theorem nonzero {z : A} (h : z ≠ 0) : φ z ≠ 0 :=
  fun he => h (hφ (he.trans (map_zero φ).symm))

omit [Nontrivial B] [Finite A] [Nontrivial A] in
include hφ in
theorem singular_label [Nontrivial (Label A)] (z : Label A) : ¬IsUnit (φ z) := by
  obtain ⟨t,ht⟩ := exists_ne z
  intro h
  exact nonzero φ hφ t.property.2.2.1 (h.mul_left_eq_zero.mp (by
    rw [← map_mul,label_mul_eq_zero ht,map_zero]))

def inspect (h : Function.Injective φ) (next : IsDomain A → Result B) : Result B := by
  match he : witness d (nilRows d) with
  | some x =>
    obtain ⟨hx,hn⟩ := witness_some d he
    have hp := (nilRows_exact d x).mp (row_mem hx)
    have hm : IsNilpotent (φ x) := ⟨p,by rw [← map_pow,hp,map_zero]⟩
    exact .found _ (nonzero φ h hn) hm.not_isUnit
  | none =>
    have : IsReduced A := reduced_of_ker (p := p) (by
      intro x hx
      have hm := (nilRows_exact d x).mpr hx
      rwa [witness_none d he,Submodule.mem_bot] at hm)
    let _ := d.decEq
    let _ := labelType d
    by_cases ht : Fintype.card (Label A) ≤ 1
    · have := Fintype.card_le_one_iff_subsingleton.mp ht
      exact next domain_of_unique
    · have := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge ht)
      have hn : labels d ≠ [] := by
        obtain ⟨z⟩ := (inferInstance : Nonempty (Label A))
        exact List.ne_nil_of_mem (labels_full d z)
      let z := (labels d).head hn
      exact .found _ (nonzero φ h z.property.2.2.1) (singular_label φ h z)

end GI.FiniteAlgebra.Nonunit
