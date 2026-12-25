module

public import GIReduce.LogSquared.Positions.TreePassiveMember

@[expose] public section

/-!
# The corrected subgroup and its right transversal, keeping all passive labels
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

def cap := 2^(2 * ∑ i ∈ B, u i)

include hs in
def reps := tails _ _ (check_iff A ρ f D s hs B h R b) s (cap B u)

include hs in
def gens := D.reduce (smallGenerators _ _ (check_iff A ρ f D s hs B h R b) s (cap B u))

include hs hu in
theorem output :
    RightCosets.Output (corrected A ρ.toPerm f h B R) (reps A ρ f D s hs B h R b u)
      (gens A ρ f D s hs B h R b u) ∧
    (reps A ρ f D s hs B h R b u).length ≤ cap B u ∧
    (gens A ρ f D s hs B h R b u).length ≤ Fintype.card X ^ 2 := by
  let _ := Finite.of_injective _ D.faithful
  have hl : (corrected A ρ.toPerm f h B R).index ≤ cap B u := by
    unfold cap
    rw [Nat.mul_comm 2,pow_mul]
    exact (corrected_index R.action _ _ (Discrepancy.joint B (joint A ρ.toPerm f h))).trans
      (Nat.pow_le_pow_left (image_size B u (fun i _ => hu i)) 2)
  have he := RightCosets.output _ _ (check_iff A ρ f D s hs B h R b) s _ hs hl
  exact ⟨⟨he.covers,he.distinct,by rw [gens,Service.Domain.reduce_eq,he.generated]⟩,
    (RightCosets.count _ he.distinct he.covers).le.trans hl,D.reduce_bound _⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

