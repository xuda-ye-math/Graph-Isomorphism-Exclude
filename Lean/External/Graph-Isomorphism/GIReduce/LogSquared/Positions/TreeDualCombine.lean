module

public import GIReduce.LogSquared.Positions.TreeDualLeaders
public import GIReduce.LogSquared.Positions.TreePassiveContraction

@[expose] public section

/-!
# Exact quotient after restriction to every inner preimage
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

open Function
variable {I H P : Type} [Group H] [Group P] {b : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) b) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

def jointRead := (allPassive s f q).rangeRestrict.prod (diagonal U)

theorem joint_iff (x : R) :
    x ∈ (jointRead s f q).ker ↔ q x.val = 1 ∧
      ∀ i, (s i).passive (f i x.val) = 1 ∧ factorAt s f i x = 1 := by
  have h : x ∈ (jointRead s f q).ker ↔
      x ∈ (allPassive s f q).rangeRestrict.ker ∧ x ∈ (diagonal U).ker := Prod.ext_iff
  rw [h,MonoidHom.ker_rangeRestrict,passive_iff,diagonal_iff]
  exact ⟨fun ⟨⟨hp,hq⟩,ha⟩ => ⟨hp,fun i => ⟨hq i,funext fun j => ha ⟨i,j⟩⟩⟩,
    fun ⟨hp,h⟩ => ⟨⟨hp,fun i => (h i).1⟩,fun a => congrFun (h a.1).2 a.2⟩⟩

variable [Finite I] [∀ i, Fintype (J i)] [∀ i j, IsSimpleGroup (T i j)]
    [∀ i j, Group.IsPerfect (T i j)]

theorem joint_onto (hf : ∀ i, Surjective (f i)) (hp : Small b P) :
    Surjective (jointRead s f q) := by
  let _ := Fintype.ofFinite ↥(leaders U)
  have hu := axis_onto s f hf
  refine jointly (diagonal U) _ (diagonal_onto U hu) (passive_small s f q hp) ?_
    (allPassive s f q).rangeRestrict_surjective
  intro a
  exact (s (occurrence U a).1).large (occurrence U a).2

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

