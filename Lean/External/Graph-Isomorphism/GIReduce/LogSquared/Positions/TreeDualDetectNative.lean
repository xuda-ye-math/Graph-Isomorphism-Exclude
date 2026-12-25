module

public import GIReduce.LogSquared.Positions.TreeDualDetectSearch

@[expose] public section

/-!
# Recover the right characteristic for every enumeration of a retained simple group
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
open Function Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] (hi : Injective σ)

variable [Finite F] [Finite G] {r : ℕ} (hw : inheritedWidth F V ≤ r)
    {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    [Finite Q] [Group.IsSolvable q.ker]
    (hr : RadicalFree Q) (main : CFSG)

open GI.Abelian.Heavy GI.LogSquared.Models

variable [IsSemisimpleModule (Family.algebra σ) V]
    {p : ℕ} [CharP F p] [Fact p.Prime] (c : CoverFacts)

attribute [local instance] alone_finite idle_solvable

include hi hw hq hr main c in
theorem Detect.from_quotient (h : highThreshold ≤ r) : Nonempty (Detect.Recognized G p r) := by
  classical
  let P := Classical.choice hr.powers
  let _ : Fintype (minima Q) := Fintype.ofFinite _
  let tables := fun i => allElements (simpleType P i)
  let j : Kept P (discard P (sectionBits r)) → Survivors P tables 512 r :=
    fun i => ⟨i.val,large_recognized σ hi hw q hq P hr main tables h i⟩
  have hh : ∀ i, (alone σ).width i ≤ r := fun _ => hw
  let _ : ∀ i, CharP ((alone σ).E i) p := fun _ => inferInstanceAs (CharP F p)
  have hm := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card G)
  have hs := (three_rates (a := normalCost) (b := lettersCost) (c := scanCost) h).2.1
  refine Detect.assemble q hq P σ hi (small_permutation σ hi hw q hq P hr main hs) ?_ ?_ hm ?_
  · intro i
    exact ⟨_,selected_cover q hq P (alone σ) main hh tables 512 (idle G)
      (fun _ => MonoidHom.id G) (alone_labels σ hi) c le_rfl (p := p) (j i)⟩
  · intro i dec B
    let u : ∀ a, CoverTable (simpleType P a) := Function.update tables i.val B
    let v : Survivors P u 512 r := ⟨i.val,large_recognized σ hi hw q hq P hr main u h i⟩
    have he : u i.val = B := Function.update_self _ _ _
    have heq : dec = Classical.typeDecidableEq (simpleType P i.val) := Subsingleton.elim _ _
    subst dec
    rw [← he]
    exact ⟨pickedModel P u 512 v,(picked (pickedModel_spec P u 512 v)).2,
      picked_ready P main u 512 c v,picked_characteristic q hq P (alone σ) main hh u 512
        (idle G) (fun _ => MonoidHom.id G) (alone_labels σ hi) c le_rfl (p := p) v⟩
  · apply retained_primary q hq P _ (alone σ) hh (idle G) (fun _ => MonoidHom.id G)
      (alone_labels σ hi) hm
    intro i
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
      (picked_degree P main tables 512 c le_rfl (j i))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end
