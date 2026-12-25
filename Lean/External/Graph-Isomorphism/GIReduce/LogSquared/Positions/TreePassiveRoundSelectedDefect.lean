module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFiltered

@[expose] public section

/-!
# Discharge the primary-kernel condition for the actual scanned selection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

variable {Z : Type} [Group Z] {U : I → Type} [∀ i, Group (U i)]
    (σ : G →* Z) (f : ∀ i, G →* U i) (data : Labels A σ f)

theorem dominates_letters (n : ℕ) : 9*n^2 ≤ (n+2)^16 := by
  calc
    _ ≤ (n+2)^4 * (n+2)^2 :=
      Nat.mul_le_mul ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left (by omega) 4))
        (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

variable (c : CoverFacts) (hb : 512 ≤ b)
include main c hb in
theorem picked_degree (i : Survivors P tables b r) :
    9*r^2 < Simple.minIndex (simpleType P i.val) :=
  (dominates_letters r).trans_lt (picked_large P main tables b c hb i).2

include q hq A t h hw main c hb in
theorem picked_nonalt [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    (i : Survivors P tables b r) :
    ¬ Simple.NaturalAlternating (simpleType P i.val) := by
  rintro ⟨m,hm,⟨e⟩⟩
  have ha := simple_order q hq P A t h hw hr i.val
  rw [Nat.card_congr e.toEquiv] at ha
  have he : EmbedsSym m (simpleType P i.val) :=
    ⟨(alternatingGroup (Fin m)).subtype.comp e.toMonoidHom,
      (alternatingGroup (Fin m)).subtype_injective.comp e.injective⟩
  exact (picked_degree P main tables b c hb i).not_ge
    ((Simple.minIndex_le_of_embedsSym he).trans (letter_rank (by omega) ha))

include hq hw data main c hb in
theorem selected_primary [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p] {m : ℕ} (hm : Nat.card G ≤ 2^m) :
    IsPGroup p (jointDefect (remainder q P (discarded P tables b r)) m) := by
  apply retained_primary q hq P _ A hw σ f data hm
  exact fun j => (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)).trans_lt
    (picked_degree P main tables b c hb j)

end Passive

end Mixed
end GI.LogSquared.Positions
end

