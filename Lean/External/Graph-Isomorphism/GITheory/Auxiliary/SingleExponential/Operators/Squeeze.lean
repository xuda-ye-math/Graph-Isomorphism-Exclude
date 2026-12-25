module

public import GITheory.Auxiliary.SingleExponential.Operators.Omission
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Two projections force a commutator to fix the source

Take three mutually commuting subgroups. On the source vector, each
element of the third subgroup can be replaced by an operator from
either of the first two enlarged coefficient algebras. To exchange
two such elements we use one replacement from each side.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common
open scoped commutatorElement

namespace Question

variable {P} (Q : Question P)

def Free (x : V) := ∀ g s, Q.test x x g s

theorem free {x : V} (all : ∀ g, ∃ s, Q.test x x g s) (full : Q.D x = ⊤) : Q.Free x := by
  intro g s
  obtain ⟨t,ht⟩ := all g
  rw [Q.ratio ht,full]
  trivial

end Question

namespace Anchor

variable {H J Z : Subgroup G} (h : H ≤ B.σ.ker) (j : J ≤ B.σ.ker) (z : Z ≤ B.σ.ker)
    (jh : ∀ a ∈ J, ∀ b ∈ H, a*b = b*a)
    (zh : ∀ a ∈ Z, ∀ b ∈ H, a*b = b*a)
    (zj : ∀ a ∈ Z, ∀ b ∈ J, a*b = b*a)

include jh zh zj z in
theorem squeeze {x : V}
    (r : ∀ g ∈ Z, P.ρ.act g x ∈ space (P.omitted h) x)
    (l : ∀ g ∈ Z, P.ρ.act g x ∈ space (P.flip.omitted j) x) :
    ⁅Z,Z⁆ ≤ P.ρ.action.stabilizer x := by
  apply Subgroup.commutator_le.mpr
  intro g hg t ht
  obtain ⟨a,ha,ea⟩ := mem.mp (r g hg)
  obtain ⟨b,hb,eb⟩ := mem.mp (l t ht)
  let atX := fun f : RowEnd K V => f.unop x
  have comm : P.ρ.act t (P.ρ.act g x) = P.ρ.act g (P.ρ.act t x) := calc
    _ = a.unop (P.ρ.act t x) := by
      rw [← ea]
      exact congrArg atX (P.rows_omitted h z (a := ⟨t,ht⟩) (zh t ht) _ ha).symm
    _ = b.unop (P.ρ.act g x) := by
      rw [← ea,← eb]
      exact congrArg atX (P.omitted_cross h j jh a ha b hb).symm
    _ = _ := by
      rw [← eb]
      exact congrArg atX (P.flip.rows_omitted j z (a := ⟨g,hg⟩) (zj g hg) _ hb)
  change P.ρ.act ⁅g,t⁆ x = x
  rw [commutatorElement_def,P.ρ.act_mul,P.ρ.act_mul,P.ρ.act_mul,comm,Semi.cancel,Semi.cancel]

variable [Finite C] [H.Normal] [J.Normal]

def first : Question P := (P.probe h).question

def second : Question P :=
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  (P.flip.probe j).question.reverse

include jh zh zj z in
theorem fixed_derived {x : V} (r : (P.first h).Free x) (l : (P.second j).Free x) :
    ⁅Z,Z⁆ ≤ P.ρ.action.stabilizer x := by
  apply P.squeeze h j z jh zh zj
  · intro g _
    have e : space (P.omitted h) (P.byRight g 1 x) = space (P.omitted h) x := r g 1
    rw [byRight,Units.val_one,right_one] at e
    exact e.le (gen _ _)
  intro g _
  have e : space (P.flip.omitted j) (P.flip.byRight g 1 x) = space (P.flip.omitted j) x := l g 1
  rw [byRight,Units.val_one,right_one] at e
  exact e.le (gen _ _)

end Anchor
end GI.Auxiliary.SingleExponential.Operators
