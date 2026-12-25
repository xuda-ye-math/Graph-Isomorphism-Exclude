module

public import GIReduce.LogSquared.Positions.TreePassiveRowList

@[expose] public section

/-!
# Lift complement labels with a faithful domain of additive size
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Y : Type} [Group S] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable (h : Labels A ρ.toPerm f) (B : Finset I)

variable [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V) (t k : ℕ)

open GI.Service
variable [Fintype I] [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]
    (i : Batch.Index A B t k)
    (q : Success R (corrected A ρ.toPerm f h B R) x y)

variable {X : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] [DecidableEq S] (D : Domain S X)

abbrev rowDomain := (D.restrict (source A ρ.toPerm f h B R x)).restrict (rowLabels A ρ.toPerm f h B R x t k i)

abbrev imageDomain :=
  (domain (fun j : {j // j ∉ B} => T j.val) Y).restrict (rowImage A ρ.toPerm f h B R x t k i)

def rowLift := (rowDomain A ρ f h B R x t k i D).lift
  (imageDomain A ρ f h B R x t k i) (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict
  (rowListAt A ρ f h B R x y t k i q)

omit [DecidableEq S] in
theorem rowLift_ok : Function.RightInverse (rowLift A ρ f h B R x y t k i q D)
    (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict :=
  Domain.lift_eq _ _ _ _ (rowListAt_top A ρ f h B R x y t k i q)
    (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict_surjective

end Passive

end Mixed
end GI.LogSquared.Positions
end

