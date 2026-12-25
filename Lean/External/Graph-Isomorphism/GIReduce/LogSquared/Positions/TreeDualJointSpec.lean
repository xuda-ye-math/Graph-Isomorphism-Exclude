module

public import GIReduce.LogSquared.Positions.TreeDualSlotData

@[expose] public section

/-!
# Package the joint inequalities for applying a change to the actual input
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

variable [Fintype I] [∀ i, Finite (G i)]
    {X : I → Type} [∀ i, Group (X i)] (x : ∀ i, H →* X i)
    {z : I → ℕ} {g : ∀ i, X i →* G i} (d : ∀ i, Stripped (g i) p (z i))
local notation "N" => MonoidHom.ker (jointRead s f q)
local notation "D" => MonoidHom.ker (strippedRead s f q x d)

variable [∀ i j, IsSimpleGroup (T i j)] [∀ i j, Group.IsPerfect (T i j)]
    [∀ i j, Finite (T i j)] [Finite H] [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) [∀ i, Finite (A.E i)] {t : ℕ}
local notation "d₁" => retained s f a


def Outcome (t : ℕ) : Prop :=
    Surjective (jointRead s f q) ∧ Small (sectionBits r) (allPassive s f q).range ∧
    IsPGroup p D ∧ D ≤ N ∧ (N).map (QuotientGroup.mk' D) ≤ center (R ⧸ D) ∧
    r.sqrt * Nat.clog 2 (R).index ≤ changeRate * (∑ i, w i) ∧
    r.sqrt * Nat.clog 2 (Nat.card ((N).map (QuotientGroup.mk' D))) ≤
      r.sqrt * (∑ i, Nat.clog 2 (z i)) + changeRate * (∑ i, w i) ∧
    (∑ i, (a i).fixedWidth) + (∑ j, (d₁ j).width) ≤ ∑ i, w i ∧
    (4*t+1) * (∑ j, (d₁ j).weight) ≤ 128 * Named.orderRate * A.squareCost ∧
    (∑ j, (d₁ j).n) ≤ 32 * ∑ i, w i ∧
    r.sqrt * (∑ j, Nat.clog 2 (Nat.card (d₁ j).tag.ψ.ker)) ≤ 1024 * ∑ i, w i ∧
    (∑ j, Nat.clog 2 (Nat.card (d₁ j).tag.pair.position)) ≤ 65 * ∑ j, (d₁ j).weight

omit [Fintype ↥(leaders (axisAt s f))] in
theorem applied (main : CFSG) (hp : Small (sectionBits r) P)
    (hj : ∀ b, q b = 1 → (∀ i, x i b = 1) → b = 1)
    (ho : ∀ i, Surjective (x i)) (hu : ∀ i, Surjective (g i))
    (h : Gap A q.ker t)
    [Fintype ↥(leaders (axisAt s (fun i => (g i).comp (x i))))] :
    Outcome s (fun i => (g i).comp (x i)) q a x d A t :=
  change s _ q a x d A main hp hj (fun i => (hu i).comp (ho i)) (fun _ _ => rfl) h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

