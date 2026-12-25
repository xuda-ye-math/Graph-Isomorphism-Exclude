module

public import GIReduce.LogSquared.Positions.TreeDualCombine

@[expose] public section

/-!
# Contract the quadratic weight for the actual diagonal quotient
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

abbrev selectedType (a : ↥(leaders U)) := T (occurrence U a).1 (occurrence U a).2

theorem old_passive_le :
    (allPassive s f q).rangeRestrict.ker ≤ q.ker.subgroupOf R := by
  rw [MonoidHom.ker_rangeRestrict]
  exact fun x hx => ((passive_iff s f q x).mp hx).1


variable [Fintype I] [∀ i, Fintype (J i)] [∀ i j, IsSimpleGroup (T i j)]
    [∀ i j, Group.IsPerfect (T i j)] [∀ i j, Finite (T i j)]
    [Finite H] [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) [∀ i, Finite (A.E i)] {t : ℕ}

theorem contracted (main : CFSG) (hf : ∀ i, Surjective (f i)) (hp : Small b P)
    (h : Gap A q.ker t) {C : ℕ} (w : ↥(leaders U) → ℕ)
    (hw : ∀ a, w a ≤ C * Nat.clog 2 (Nat.card (selectedType s f a))) :
    (4*t+1) * ∑ a, w a ≤ C * Named.orderRate * A.squareCost := by
  have hd := diagonal_onto U (axis_onto s f hf)
  exact contraction A q.ker t R (diagonal U) (allPassive s f q).rangeRestrict hd
    (passive_small s f q hp) (fun a => (s (occurrence U a).1).large (occurrence U a).2)
    (old_passive_le s f q) h main w hw

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

