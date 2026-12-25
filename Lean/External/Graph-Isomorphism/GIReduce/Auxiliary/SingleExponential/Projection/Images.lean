module

public import GIReduce.Auxiliary.SingleExponential.Projection.Choice

@[expose] public section

/-!
# Concrete image bases and a specified test at the identity

Apply the supplied coefficient bases to all ambient basis vectors.
Canonical elimination removes exactly the dependencies of the two
actions. An image-unit witness always lifts to an original unit.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable {F V A B : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    {n m l : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F A) (c : Basis (Fin l) F B)

def imageRows := ((List.finRange m).map a).map (coeff F A V).toLinearMap

theorem image_span : rowSpan F (imageRows (V := V) a) = (image F A V).toSubmodule := by
  rw [imageRows,row_span_map,rowSpan_basis,Submodule.map_top]
  rfl

variable [DecidableEq F]

def imageBasis : IndexedBasis F (image F A V) :=
  explicitBasis (rowEndBasis b) _ (imageRows a) (image_span a)

theorem image_size : (imageBasis b a).1 ≤ n*n := explicitBasis_length _ _ _ _

variable {G : Type*} [Group G] (P : Pair F G V A B)

include P in
omit [DecidableEq F] in
theorem independent :
    Cross (Side.fixed (image F A V)).operators (image F B V) := by
  have h : Cross (F := F) (V := V) (image F A V) (image F B V) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact row_ext fun x => (P.cross u v x).symm
  apply h.mono _ (Set.Subset.refl _)
  rintro _ (hu|⟨⟨g,v⟩,rfl⟩)
  · exact hu
  have e : g = 1 := Subsingleton.elim _ _
  rw [e,Side.correction]
  exact extend_mem v

omit [DecidableEq F] in
theorem identity_iff [Module.Finite F A] [Module.Finite F B] (x y : V) :
    1 ∈ (Side.fixed (image F A V)).question (image F B V) x y ↔
      1 ∈ P.solutions x y := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨u,rfl⟩ := preimage F A V u
    obtain ⟨v,rfl⟩ := preimage F B V v
    erw [Side.correction] at h
    exact ⟨u,v,by rw [Pair.move_apply,Context.move_apply,P.D.one]; exact h⟩
  · rintro ⟨u,v,h⟩
    rw [Pair.move_apply,Context.move_apply,P.D.one] at h
    exact ⟨imageUnit F A V u,imageUnit F B V v,by erw [Side.correction]; exact h⟩

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)

def test (x y : V) : Bool :=
  (Side.specified e b (A := Side.fixed (image F A V))
    (imageBasis b a).2 (imageBasis b c).2 x y 1).isSome

theorem test_iff (x y : V) : test b a c e x y ↔ 1 ∈ P.solutions x y := by
  let := Module.Finite.of_basis a
  let := Module.Finite.of_basis c
  unfold test
  exact (Side.specified_iff (A := Side.fixed (image F A V)) (D := image F B V)
    e b (imageBasis b a).2 (imageBasis b c).2 x y 1 (independent P)).trans (identity_iff P x y)

end GI.Auxiliary.SingleExponential.Model
