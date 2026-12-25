module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDetectAxis

@[expose] public section

/-!
# Both kernel and detecting representation statements for the same retained subgroup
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

variable (c : CoverFacts) (hb : 512 ≤ b)

omit [Fintype I] in
include hq hw data main c hb in
theorem selected_representation [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    (j : Survivors P tables b r) :
    ∃ i, squareAction (simpleType P j.val) (A.E i) r := by
  let H := retained q P (discarded P tables b r)
  let _ := remainder_solvable q P (discarded P tables b r)
  let _ : Group.IsSolvable (σ.comp H.subtype).range :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective
      (show (σ.comp H.subtype).range ≤ σ.range from by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩))
  let _ : ∀ i, Finite ((A.onGroup H.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  exact terminal_representation _ _ _ (restrictLab A σ f data H)
    _ (remainder_onto q hq P (discarded P tables b r)) (Nat.clog 2 (Nat.card G))
    (H.card_le_card_group.trans (Nat.le_pow_clog (by decide) _)) hw
    (fun x => (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)).trans_lt
      (picked_degree P main tables b c hb x)) j

include hq hw data main c hb in
theorem selected_commuting [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p] {m : ℕ} (hm : Nat.card G ≤ 2^m) :
    IsPGroup p (jointDefect (remainder q P (discarded P tables b r)) m) ∧
      ∀ j : Survivors P tables b r, ∃ i, squareAction (simpleType P j.val) (A.E i) r :=
  ⟨selected_primary q hq P A main hw tables b σ f data c hb hm,
    selected_representation q hq P A main hw tables b σ f data c hb⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

