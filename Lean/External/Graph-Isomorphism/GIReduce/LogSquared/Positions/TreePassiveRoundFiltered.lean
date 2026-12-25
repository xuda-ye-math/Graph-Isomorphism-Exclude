module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDefectBound

@[expose] public section

/-!
# The scanned subgroup has a solvable residual kernel and a primary joint defect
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

omit [∀ i, DecidableEq (simpleType P i)] [Finite G] in
theorem remainder_solvable [Group.IsSolvable q.ker] :
    Group.IsSolvable (remainder q P omitSet).ker := by
  rw [remainder_ker]
  exact Group.isSolvable_of_isSolvable_injective
    (f := (retained q P omitSet).subtype.subgroupComap q.ker)
    (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.val) hxy)))

omit [Finite G] [Fintype I] [∀ i, Finite (A.E i)] in
include data in
theorem restrictLab (H : Subgroup G) :
    Labels (A.onGroup H.subtype) (σ.comp H.subtype) (fun i => (f i).comp H.subtype) where
  detect x hx hy := Subtype.ext (data.detect x.val hx hy)
  central i x hx := data.central i x.val hx

omit [∀ i, DecidableEq (simpleType P i)] in
include hq hw data in
theorem retained_primary [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p] {m : ℕ} (hm : Nat.card G ≤ 2^m)
    (hs : ∀ j : Kept P omitSet, r^2 < Simple.minIndex (simpleType P j.val)) :
    IsPGroup p (jointDefect (remainder q P omitSet) m) := by
  let H := retained q P omitSet
  let _ := remainder_solvable q P omitSet
  let _ : Group.IsSolvable (σ.comp H.subtype).range :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective
      (show (σ.comp H.subtype).range ≤ σ.range from by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩))
  let _ : ∀ i, Finite ((A.onGroup H.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  let _ : ∀ i, CharP ((A.onGroup H.subtype).E i) p := fun i => inferInstanceAs (CharP (A.E i) p)
  exact large_primary _ _ _ (restrictLab A σ f data H)
    _ (remainder_onto q hq P omitSet) m (H.card_le_card_group.trans hm) hw hs

end Passive

end Mixed
end GI.LogSquared.Positions
end

