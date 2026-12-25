module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Restrict
public import GIReduce.Position.Batches.Canonical
public import GIReduce.Algebra.Finite.UnitLift
public import GIReduce.Algebra.Finite.UnitTest

@[expose] public section

/-!
# A common unit by testing two row spaces

On the right regular module, any unit translating the homogeneous
space to the inhomogeneous one belongs to the latter, as witnessed
by the image of the identity. Conversely a single passing unit
translates the entire space, including its singular elements.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches MulOpposite Module

variable {p : ℕ} [Fact p.Prime] {C : Type} [Ring C] [Algebra (ZMod p) C]
    {m : ℕ} (b : Basis (Fin m) (ZMod p) C)

def rows (S : Submodule (ZMod p) C) : List C :=
  let a := standardBasis b S
  (List.finRange a.1).map fun i => (a.2 i).val

theorem rows_span (S : Submodule (ZMod p) C) : rowSpan (ZMod p) (rows b S) = S := by
  let a := standardBasis b S
  change rowSpan (ZMod p) ((List.finRange a.1).map (S.subtype ∘ a.2)) = S
  rw [← List.map_map,row_span_map,rowSpan_basis,Submodule.map_subtype_top]

def post (p : ℕ) [Fact p.Prime] (C : Type) [Ring C] [Algebra (ZMod p) C] :
    Cᵐᵒᵖ →ₐ[ZMod p] End (ZMod p) C := Algebra.lsmul (ZMod p) (ZMod p) C

theorem post_apply (a : Cᵐᵒᵖ) (x : C) : post p C a x = x * a.unop := rfl

variable (S T : Submodule (ZMod p) C)

def raw : Option Cᵐᵒᵖ :=
  TwoCopies.unitTest (b.map (opLinearEquiv (ZMod p))) (post p C)
    (Coordinates.fromBasis b) (rows b S) (rows b T) (Basis.singleton (Fin 1) (ZMod p))

theorem raw_some {u : Cᵐᵒᵖ} (h : raw b S T = some u) :
    IsUnit u ∧ S.map (post p C u) = T := by
  have e := TwoCopies.unitTest_some _ _ _ _ _ _ h
  rwa [rows_span,rows_span] at e

def find : Option Cˣ :=
  (raw b S T).pmap (p := IsUnit) (fun u hu => withInverse b u.unop hu.unop)
    (fun _ h => (raw_some b S T h).1)

theorem find_some {u : Cˣ} (h : find b S T = some u) :
    S.map (post p C (op u.val)) = T := by
  obtain ⟨v,_,e,rfl⟩ := Option.pmap_eq_some_iff.mp h
  exact (raw_some b S T e).2

theorem find_iff : (find b S T).isSome ↔ ∃ u : Cˣ, S.map (post p C (op u.val)) = T := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,find_some b S T e⟩
  · rintro ⟨u,e⟩
    rw [find,Option.isSome_pmap,raw,TwoCopies.unitTest_iff,rows_span,rows_span]
    exact ⟨Units.opEquiv.symm (op u),e⟩

end GI.Auxiliary.SingleExponential.Components.Common
