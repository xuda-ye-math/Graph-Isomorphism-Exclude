module

public import GIReduce.LogSquared.Positions.TreeDualAccount

@[expose] public section

/-!
# Omitting repetitions preserves the joint inherited width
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
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable [∀ i, Fintype (J i)] {w : I → ℕ}
    (a : ∀ i, Account p r (w i) (s i))
local notation "Y" => leaders (axisAt s f)

def retained (j : ↥Y) : Piece (selectedType s f j) p r :=
  (a (occurrence U j).1).piece (occurrence U j).2

variable [Fintype I] [Fintype ↥(leaders (axisAt s f))]

theorem retained_total :
    (∑ i, (a i).fixedWidth) + (∑ j, (retained s f a j).width) ≤ ∑ i, w i := by
  classical
  let c (k : Σ i, J i) := ((a k.1).piece k.2).width
  have h : (∑ j, (retained s f a j).width) ≤ ∑ k, c k :=
    Finset.sum_le_sum_of_injOn (occurrence U) (occurrence U).injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  rw [Fintype.sum_sigma] at h
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (a i).total

theorem retained_prices :
    (∑ j, (retained s f a j).n) ≤ 32 * ∑ i, w i ∧
    r.sqrt * (∑ j, Nat.clog 2 (Nat.card (retained s f a j).tag.ψ.ker)) ≤
      1024 * ∑ i, w i ∧
    (∑ j, Nat.clog 2 (Nat.card (retained s f a j).tag.pair.position)) ≤
      65 * ∑ j, (retained s f a j).weight := by
  have hb := (Nat.le_add_left _ _).trans (retained_total s f a)
  have h := tagged_totals (fun j => (retained s f a j).tag) hb
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

