module

public import GIReduce.LogSquared.Positions.TreePassiveDomain

@[expose] public section

/-!
# Generate the row stabilizer and its full complement image from the successful span test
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

abbrev indexEq : DecidableEq (Batch.Index A B t k) := by
  let _ : DecidableEq A.Vectors := inferInstanceAs (DecidableEq (Σ j, A.V j))
  let _ : DecidableEq A.Forms := inferInstanceAs (DecidableEq (Σ j, A.covectors j))
  let _ : DecidableEq A.Frame := inferInstanceAs (DecidableEq (List A.Vectors × List A.Forms))
  unfold Batch.Index
  infer_instance

attribute [local instance] indexEq

abbrev indexType : Fintype (Batch.Index A B t k) := Batch.enumeration A.catalogue B t k

attribute [local instance] indexType

def rowListAt := stabRows q.gens (rows A ρ.toPerm f h B R x t k) i

theorem rowListAt_top : listGroup (rowListAt A ρ f h B R x y t k i q) = ⊤ :=
  stabRows_generated _ _ _ q.top

theorem rowListAt_length :
    (rowListAt A ρ f h B R x y t k i q).length ≤
      (A.catalogue.rows t k).length * (2*q.gens.length) :=
  (stabRows_length _ _ _).trans
    (Nat.mul_le_mul_right _ (index_count A.catalogue B t k))

def imageListAt := (rowListAt A ρ f h B R x y t k i q).map
  (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict

theorem imageListAt_top : listGroup (imageListAt A ρ f h B R x y t k i q) = ⊤ := by
  rw [imageListAt,listGroup_map,rowListAt_top,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict_surjective

end Passive

end Mixed
end GI.LogSquared.Positions
end

