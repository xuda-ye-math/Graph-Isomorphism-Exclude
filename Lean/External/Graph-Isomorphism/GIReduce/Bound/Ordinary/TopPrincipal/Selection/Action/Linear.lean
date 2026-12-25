module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Split
public import GITheory.Algebra.Finite.Solvable.Cyclic
public import GITheory.Algebra.Finite.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The linear action on an individual selected slot

Generators of the simultaneous matrix algebra lift uniquely through
its faithful embedding. Their preimages generate the full matrix
algebra on the slot, which gives absolute irreducibility over the
chosen extension field.
-/

namespace GI.Vector.Affine.Frame.SelectedSlot

open GI.FiniteAlgebra Module TensorProduct

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (s : SelectedSlot N)
    {E : Type} [Field E] [Algebra N.powerBase.K E]
    (f : End E (Fin n → E) →ₐ[E] End E (E ⊗[N.powerBase.K] N.V))
    (hi : Function.Injective f)
    (hr : f.range = Algebra.adjoin E (Set.range fun u : s.U =>
      (FourthPower.change E N.powerBase.representation).act u.val))

include hi hr

theorem linear_exists :
    ∃ ρ : LinearRight E s.U (Fin n → E), ∀ u,
      f (ρ.act u) = (FourthPower.change E N.powerBase.representation).act u.val := by
  let D := FourthPower.change E N.powerBase.representation
  have hu (u : s.U) : D.act u.val ∈ f.range := by
    rw [hr]
    exact Algebra.subset_adjoin (Set.mem_range_self u)
  choose A hA using (show ∀ u : s.U, ∃ a, f a = D.act u.val from hu)
  refine ⟨⟨A, ?_, ?_⟩, hA⟩
  · have he : A 1 = 1 := hi (by rw [hA, Subgroup.coe_one, D.act_one_op, map_one])
    intro x
    rw [he]
    rfl
  intro u v
  have he : A (u*v) = A v * A u := by
    apply hi
    rw [hA, Subgroup.coe_mul, D.act_mul_op, map_mul, hA, hA]
  intro x
  rw [he]
  rfl

variable (ρ : LinearRight E s.U (Fin n → E))
    (hρ : ∀ u, f (ρ.act u) = (FourthPower.change E N.powerBase.representation).act u.val)

include hρ in
theorem full_operators : ρ.operators = ⊤ := by
  have hle : f.range ≤ ρ.operators.map f := by
    rw [hr]
    apply Algebra.adjoin_le
    rintro _ ⟨u, rfl⟩
    exact ⟨ρ.act u, ρ.act_mem u, hρ u⟩
  apply top_unique
  intro A _
  obtain ⟨B, hB, h⟩ := hle (show f A ∈ f.range from ⟨A, rfl⟩)
  rwa [← hi h]

include hρ in
theorem linear_simple : ρ.Simple := by
  intro U hU
  by_cases h : U = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one E hn
  right
  apply top_unique
  intro y _
  have ht : φ.smulRight y ∈ ρ.operators := by
    rw [s.full_operators f hi hr ρ hρ]
    exact Algebra.mem_top
  exact ρ.invariant_operators U hU _ ht ⟨x, hx, by rw [LinearMap.smulRight_apply, hφ, one_smul]⟩

omit hr in
include hρ in
theorem scalar_iff (he : IsField (N.action.intertwiners ⊤)) (u : s.U) :
    s.π u = 1 ↔ ∃ c : Eˣ, ∀ x, ρ.act u x = (c : E) • x := by
  rw [s.change_scalar_iff he E u, ← hρ]
  apply exists_congr
  intro c
  rw [← f.commutes, hi.eq_iff]
  exact LinearMap.ext_iff

end GI.Vector.Affine.Frame.SelectedSlot
