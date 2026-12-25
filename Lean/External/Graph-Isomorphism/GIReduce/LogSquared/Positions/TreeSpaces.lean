module

public import GIReduce.LogSquared.Positions.TreeRow
public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# Subspaces closed under a row algebra and the cyclic subspace of a vector
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra Module
namespace Batch

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : Subalgebra F (RowEnd F V))

def Stable (P : Submodule F V) :=
  ∀ a ∈ A, ∀ x ∈ P, a.unop x ∈ P

theorem stable_unit {P : Submodule F V} (h : Stable A P)
    (u : (RowEnd F V)ˣ) (hu : u.val ∈ A) (hv : (↑u⁻¹ : RowEnd F V) ∈ A) :
    P.map u.val.unop = P := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h _ hu _ hy
  · intro hx
    refine ⟨_,h _ hv _ hx,?_⟩
    rw [← row_mul,Units.inv_mul,row_one]

def generated (x : V) : Submodule F V :=
  (cyclicMap F A x).range

theorem generated_iff (x y : V) :
    y ∈ generated A x ↔ ∃ a ∈ A, a.unop x = y := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.val,a.property,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨a,ha⟩,h⟩

theorem generated_stable (x : V) : Stable A (generated A x) := by
  intro a ha y hy
  obtain ⟨b,hb,rfl⟩ := (generated_iff A x y).mp hy
  exact (generated_iff A x _).mpr ⟨_,A.mul_mem hb ha,rfl⟩

theorem generated_unit (x : V) (u : (RowEnd F V)ˣ)
    (hu : u.val ∈ A) (hv : (↑u⁻¹ : RowEnd F V) ∈ A) :
    generated A (u.val.unop x) = generated A x := by
  ext y
  rw [generated_iff,generated_iff]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,A.mul_mem hu hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,A.mul_mem hv hb,by rw [← row_mul,← mul_assoc,Units.mul_inv,one_mul]⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

