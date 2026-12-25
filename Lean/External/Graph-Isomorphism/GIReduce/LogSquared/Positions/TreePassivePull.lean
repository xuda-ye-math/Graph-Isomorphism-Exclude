module

public import GIReduce.LogSquared.Positions.TreePassiveLift

@[expose] public section

/-!
# Pull a projected row back with the entire kernel of the restricted action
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

def frozenRow := held (ρ.comap (rowInclusion A ρ.toPerm f h B R x t k i))
  (fun j => (f j).comp (rowInclusion A ρ.toPerm f h B R x t k i)) (rowDomain A ρ f h B R x t k i D)
  (rowListAt A ρ f h B R x y t k i q) B

theorem frozenRow_eq : listGroup (frozenRow A ρ f h B R x y t k i q D) =
    (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict.ker := by
  rw [frozenRow,held_eq _ _ _ _ (rowListAt_top A ρ f h B R x y t k i q)]
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
  rfl

theorem frozenRow_length : (frozenRow A ρ f h B R x y t k i q D).length ≤ Fintype.card X ^ 2 :=
  freeze_length _ _ _ _ _

def pullRow {P : Set (rowImage A ρ.toPerm f h B R x t k i)} (a : Stack.Reply P) :=
  preimageReply (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict _ _
    (rowLift_ok A ρ f h B R x y t k i q D) (frozenRow_eq A ρ f h B R x y t k i q D)
    (rowDomain A ρ f h B R x t k i D) a

end Passive

end Mixed
end GI.LogSquared.Positions
end

