module

public import GIReduce.LogSquared.Positions.TreePassiveRoundForcedPrime

@[expose] public section

/-!
# Every surviving model is defined in the common active characteristic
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
    [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p]

omit [Fintype I] in
include hq hw data main c hb in
theorem picked_characteristic (j : Survivors P tables b r) :
    (pickedModel P tables b j).1.val.p = p := by
  obtain ⟨i,hi⟩ := selected_representation q hq P A main hw tables b σ f data c hb j
  exact forced_prime (picked_ready P main tables b c j) hi hb
    (picked_large P main tables b c hb j).1

omit [Fintype I] in
include hq hw data main c hb in
theorem selected_cover (j : Survivors P tables b r) :
    Nonempty (NaturalCover (simpleType P j.val) p (pickedWidth P tables b j)) := by
  have he := picked_characteristic q hq P A main hw tables b σ f data c hb (p := p) j
  rw [← he]
  exact picked_cover P main tables b c j

include hq hw data main c hb in
theorem selected_native {m : ℕ} (hm : Nat.card G ≤ 2^m) :
    IsPGroup p (jointDefect (remainder q P (discarded P tables b r)) m) ∧
      ∀ j : Survivors P tables b r,
        Nonempty (NaturalCover (simpleType P j.val) p (pickedWidth P tables b j)) :=
  ⟨selected_primary q hq P A main hw tables b σ f data c hb hm,
    selected_cover q hq P A main hw tables b σ f data c hb⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

