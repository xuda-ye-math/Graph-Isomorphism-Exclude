module

public import GIReduce.LogSquared.Positions.TreeDualPrepare
public import GIReduce.LogSquared.Positions.TreePassiveRoundFiltered
public import GITheory.Group.Semisimple.Permutation

@[expose] public section

/-!
# The order cutoff is invariant under ambient conjugation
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
open Function GI.Abelian.Heavy
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] (b : ℕ)

def discard : Finset (Index P) := by
  classical
  exact Finset.univ.filter fun i => Nat.card (simpleType P i) ≤ 2^b

theorem discarded (i : Index P) :
    i ∈ discard P b ↔ Nat.card (simpleType P i) ≤ 2^b := by
  classical
  simp [discard]

def upperPart : Subgroup Q :=
  ⨆ i : Kept P (discard P b), (component P i.val).range

theorem upper_normal : (upperPart P b).Normal := by
  constructor
  intro x hx g
  let e := MulAut.conj g
  suffices upperPart P b ≤ (upperPart P b).comap e.toMonoidHom from this hx
  refine iSup_le fun i => map_le_iff_le_comap.mp ?_
  obtain ⟨j,he⟩ := component_transport P e i.val
  have hj : Nat.card (simpleType P j) = Nat.card (simpleType P i.val) := by
    rw [← component_card,← component_card,← he,card_map_of_injective e.injective]
  have hk : j ∉ discard P b := by
    rw [discarded,hj,← discarded]
    exact i.property
  rw [he]
  exact le_iSup (fun k : Kept P (discard P b) => (component P k.val).range) ⟨j,hk⟩

theorem layer_normal : (layer q P).Normal := by
  suffices h : (Upper.system P).product.range.Normal from h.comap q
  rw [Movement.Blocks.image]
  constructor
  intro x hx g
  let e := MulAut.conj g
  let R := ⨆ i, (component P i).range
  suffices R ≤ R.comap e.toMonoidHom from this hx
  refine iSup_le fun i => map_le_iff_le_comap.mp ?_
  obtain ⟨j,he⟩ := component_transport P e i
  rw [he]
  exact le_iSup (fun k => (component P k).range) j

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

