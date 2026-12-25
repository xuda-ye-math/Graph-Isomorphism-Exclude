module

public import GIReduce.LogSquared.Positions.TreePassiveFreeze

@[expose] public section

/-!
# Membership in the corrected kernel from bounded lists and basis tests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I] (B : Finset I)

def held := freeze ρ f D s (Finset.univ \ B).toList

include hs in
theorem held_eq : listGroup (held ρ f D s B) = (Discrepancy.outside f ρ.toPerm B).ker := by
  rw [outside_eq]
  ext g
  rw [held,freeze_iff ρ f D s hs,supported_iff]
  simp

include hs in
def fixedList := fullList _ _ (held_eq ρ f D s hs B)

include hs in
theorem fixed_length : (fixedList ρ f D s hs B).length ≤ Fintype.card X^2 := by
  rw [fixedList,fullList,liftList_length]
  exact freeze_length ρ f D s _


variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

include hs in
def check := Batch.member R.action b _ (fixedList ρ f D s hs B)
  (fun g => decide (Discrepancy.inside f B g = 1))

include hs in
theorem check_iff (g : S) :
    check ρ f D s hs B R b g ↔ g ∈ corrected A ρ.toPerm f h B R := by
  apply Batch.member_iff R.action b _ _
    (Discrepancy.separate _ _ (Discrepancy.joint B (joint A ρ.toPerm f h)))
    _ (fullList_eq _ _ (held_eq ρ f D s hs B))
  exact fun _ => decide_eq_true_iff

end Passive

end Mixed
end GI.LogSquared.Positions
end

