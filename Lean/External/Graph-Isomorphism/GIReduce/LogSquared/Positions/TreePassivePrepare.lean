module

public import GIReduce.LogSquared.Positions.TreePassiveMatch

@[expose] public section

/-!
# Construct normalized correcting units for every batch of the passive node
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

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

include hs hu in
def stepAt : Batch.Step R (corrected A ρ.toPerm f h B R) x y :=
  Batch.prepare R _ x y (matchSpans A ρ f D s hs B h R b u hu x y field a)
    (fun g => (preliminaryUnit A ρ f D s hs B h R b u x y field a g).getD 1)
    (unit_carries A ρ f D s hs B h R b u hu x y field a)

include hs hu in
def sectionAt : R.Corrections ⊤ (space A ρ f B h R x) where
  coeff g := if check ρ f D s hs B R b g.val then 1
    else (preliminaryUnit A ρ f D s hs B h R b u x x field a g.val).getD 1
  identity := ite_eq_left ((check_iff A ρ f D s hs B h R b _).mpr
    (Subgroup.one_mem _))
  carries g := by
    split
    · next hg =>
        have hm := (check_iff A ρ f D s hs B h R b _).mp hg
        rw [R.move_basic,R.orbitSpan_preserved _ x g.val hm]
    · exact unit_carries A ρ f D s hs B h R b u hu x x field a g.val g.property.2

include hs hu in
theorem sectionAt_kernel (g : R.batchGroup ⊤ (space A ρ f B h R x))
    (hg : g.val ∈ corrected A ρ.toPerm f h B R) :
    (sectionAt A ρ f D s hs B h R b u hu x field a).coeff g = 1 :=
  ite_eq_left ((check_iff A ρ f D s hs B h R b _).mpr hg)


end Passive

end Mixed
end GI.LogSquared.Positions
end

