module

public import GIReduce.LogSquared.Positions.TreeDualPermute

@[expose] public section

/-!
# Factor the inner group out of the automorphism count
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function GI.Simple
variable {E I : Type} [Group E] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (p : E →* ∀ i, T i) (ho : Surjective p) (hz : p.ker ≤ center E)

omit [∀ i, IsSimpleGroup (T i)] in
theorem lifts_perfect {Q : Type} [Group Q] {u : E →* Q} {f : ∀ i, T i →* Q}
    (D : ∀ i, Lift u (f i)) (hg : (⨆ i, (D i).L) = ⊤) :
    Group.IsPerfect E := by
  constructor
  apply top_unique
  rw [← hg]
  apply iSup_le
  intro i
  rw [← commutator_eq_self (H := (D i).L),commutator_def]
  exact commutator_mono le_top le_top

variable [Fintype I] [∀ i, Finite (T i)] [Group.IsPerfect E]

def outerPrice (T : I → Type) [∀ i, Group (T i)] :=
  ∏ i, Nat.card I * Nat.card (Outer (T i))

include ho hz in
theorem auto_count [Finite E] :
    Nat.card (MulAut E) ≤ outerPrice T * Nat.card E := by
  classical
  choose c hc using fun a i => coord_code p ho hz a i
  have hi : Injective c := by
    intro a b he
    apply CentralProjection.automorphism_ext p hz
    intro x
    funext i
    rw [← hc a i x,← hc b i x,he]
  have h := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_pi] at h
  simp only [Nat.card_prod,automorphism_order,← mul_assoc,Finset.prod_mul_distrib] at h
  refine h.trans (Nat.mul_le_mul ?_ ?_)
  · rw [outerPrice,Finset.prod_mul_distrib]
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_surjective _ ho

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

