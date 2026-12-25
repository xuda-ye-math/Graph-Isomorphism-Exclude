module

public import GITheory.LogSquared.Models.InnerAction
public import GITheory.LogSquared.Classical.Covectors

@[expose] public section

/-!
# Using the original spanning lists in a fourth-power search
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

variable {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A]
    [DecidableEq E] {τ : G →* (X ≃ₗ[E] X)} {table : List G}

omit [DecidableEq E] in
theorem paired_spans {forms : List (Dual E X)} (hf : Spans E forms) :
    Spans E ((dualProducts forms).map (pairing E X)) :=
  (products_span (products_span hf)).image (pairing E X).toLinearMap (pairing E X).surjective

theorem matrix_readout (h : FourthLists (A := A) τ Q table)
    {u : List A} (hu : ∀ x, x ∈ u)
    {v : List X} (hv : Spans E v) {forms : List (Dual E X)} (hf : Spans E forms)
    {s : List J} (hg : listGroup s = ⊤) :
    FourthLines Q (unpair (fixedList (squareAction (squareAction τ))
      (dualAction (squareRight (squareRight Q))) table
      (tuples u (searchLength (Fintype.card A) (finrank E X)))
      (products_span (products_span hv)) ((dualProducts forms).map (pairing E X)) s
      ((finrank E X)^(768 + 8*GI.CFSG.Scale.outerPower)))) :=
  h hu (products_span (products_span hv)) (paired_spans hf) hg

theorem matrix_output (h : FourthLists (A := A) τ Q table)
    {v : List X} (hv : Spans E v) {forms : List (Dual E X)} (hf : Spans E forms)
    {s : List J} (hg : listGroup s = ⊤) :
    HasLines Q := by
  have hall : ∀ x : A, x ∈ Finset.univ.toList := fun x => by simp
  exact ⟨_,matrix_readout h hall hv hf hg⟩

end GI.LogSquared.Models

