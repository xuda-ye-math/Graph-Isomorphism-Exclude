module

public import GITheory.Auxiliary.Projection.Space

@[expose] public section

/-!
# Preserving a subspace and restricting a set of operators

An ambient unit in a finite subalgebra has its inverse in that
subalgebra. We use this for pointwise tests without selecting an
inverse of a linear system.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

section Units

variable {R : Type*} [Ring R] [Algebra F R] (B : Subalgebra F R) [Finite B]

theorem inverse_mem {t : Rˣ} (h : t.val ∈ B) : (t⁻¹).val ∈ B := by
  let f : B → B := fun b => ⟨b.val*t.val,B.mul_mem b.property h⟩
  have hf : Function.Injective f := by
    intro b c he
    have e : b.val*t.val = c.val*t.val := congrArg Subtype.val he
    exact Subtype.ext (t.mul_left_inj.mp e)
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hf 1
  have e : b.val*t.val = 1 := congrArg Subtype.val hb
  rw [← show b.val = (t⁻¹).val from t.mul_left_inj.mp (e.trans t.inv_val.symm)]
  exact b.property

def restrictUnit (t : Rˣ) (h : t.val ∈ B) : Bˣ :=
  ⟨⟨t.val,h⟩,⟨(t⁻¹).val,inverse_mem B h⟩,Subtype.ext t.val_inv,Subtype.ext t.inv_val⟩

end Units

def preserve (U : Submodule F V) : Subalgebra F (RowEnd F V) where
  carrier := {a | ∀ y ∈ U, a.unop y ∈ U}
  zero_mem' _ _ := U.zero_mem
  add_mem' {a b} ha hb y hy := U.add_mem (ha y hy) (hb y hy)
  one_mem' _ hy := hy
  mul_mem' {a b} ha hb y hy := hb _ (ha _ hy)
  algebraMap_mem' c y hy := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact U.smul_mem c hy

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {D E : Subalgebra F (RowEnd F V)} {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

theorem acts (ha : a ∈ preserve U) (h : x ∈ U) : a.unop x ∈ U := ha x h

theorem space_subset (h : x ∈ U) (hd : D ≤ preserve U) : space D x ≤ U := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem.mp hy
  exact acts (hd ha) h

theorem internal (x : V) : D ≤ preserve (space D x) :=
  fun _ ha _ hy => space_preserved hy ha

theorem push_space (h : p.val ∈ D) (hx : y ∈ space D x) :
    push y p ∈ space D x := space_preserved hx h

theorem internal_unit [Finite D] (h : p.val ∈ D) : space D (push x p) = space D x := by
  refine le_antisymm (space_le (push_space h (gen _ _))) (space_le ?_)
  simpa using push_space (inverse_mem D h) (gen D (push x p))

def generated (P : Set (RowEnd F V)) (U : Submodule F V) :=
  Algebra.adjoin F (P ∩ (preserve U : Set (RowEnd F V)))

theorem mem_generated (ha : a ∈ P) (hu : a ∈ preserve U) : a ∈ generated P U :=
  Algebra.subset_adjoin ⟨ha,hu⟩

theorem preserves : generated P U ≤ preserve U :=
  Algebra.adjoin_le fun _ h => h.2

theorem generated_le (h : P ⊆ D) : generated P U ≤ D :=
  Algebra.adjoin_le fun _ ha => h ha.1

end GI.Auxiliary.Projection
