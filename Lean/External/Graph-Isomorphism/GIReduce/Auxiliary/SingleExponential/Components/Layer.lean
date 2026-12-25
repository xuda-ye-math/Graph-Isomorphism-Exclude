module

public import GITheory.Auxiliary.SingleExponential.Components.Layer
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Canonical coordinates on one component of a semisimple algebra

Reduce the image of right multiplication by the central idempotent.
The resulting basis displays the simple corner inside the original
coefficient algebra and requires no choice of matrix units.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.FiniteAlgebra GI.Position.Batches Module

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [DecidableEq F] {n : ℕ}
    (b : Basis (Fin n) F A) (i : Label A)

abbrev cornerSpace (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] (j : Label B) :=
  LinearMap.range (inject F j)

def cornerBasis : IndexedBasis F (Corner i) :=
  let d := standardBasis b (cornerSpace F i)
  let e := LinearEquiv.ofInjective (inject F i) (inject_injective F i)
  ⟨d.1,d.2.map e.symm⟩

theorem cornerBasis_apply (j : Fin (cornerBasis b i).1) :
    inject F i ((cornerBasis b i).2 j) = ((standardBasis b (cornerSpace F i)).2 j).val := by
  let e := LinearEquiv.ofInjective (inject F i) (inject_injective F i)
  exact congrArg Subtype.val (e.apply_symm_apply ((standardBasis b (cornerSpace F i)).2 j))

theorem full_rank (C : Subalgebra F A) :
    C = ⊤ ↔ (standardBasis b C.toSubmodule).1 = n := by
  let := Module.Finite.of_basis b
  have d := (finrank_eq_card_basis (standardBasis b C.toSubmodule).2).trans (Fintype.card_fin _)
  have a := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  rw [← d,← a]
  constructor
  · rintro rfl
    exact finrank_top F A
  · intro h
    have e := Submodule.eq_top_of_finrank_eq h
    exact top_unique fun x _ => show x ∈ C.toSubmodule by rw [e]; trivial

end GI.Auxiliary.SingleExponential.Components
