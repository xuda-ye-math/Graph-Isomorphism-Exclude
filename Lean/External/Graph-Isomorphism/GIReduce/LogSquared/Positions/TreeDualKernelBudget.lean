module

public import GIReduce.LogSquared.Positions.TreeDualChosenSum

@[expose] public section

/-!
# Charge the primary quotient and the joint index against the same inherited widths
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

include a in
theorem kernel_budget (hj : ∀ b, q b = 1 → (∀ i, x i b = 1) → b = 1)
    (hf : ∀ i b, g i (x i b) = f i b) :
    IsPGroup p D ∧ D ≤ N ∧ (N).map (QuotientGroup.mk' D) ≤ center (R ⧸ D) ∧
    r.sqrt * Nat.clog 2 (R).index ≤ changeRate * (∑ i, w i) ∧
    r.sqrt * Nat.clog 2 (Nat.card ((N).map (QuotientGroup.mk' D))) ≤
      r.sqrt * (∑ i, Nat.clog 2 (z i)) + changeRate * (∑ i, w i) := by
  have : ∀ i, Group.IsPerfect (s i).E := fun i => (a i).perfect
  obtain ⟨hd,hle,hc,hm⟩ := residue s f q x d hj hf
  refine ⟨hd,hle,hc,joint_bills (gate_index s f) hm ?_ ?_ (fun i => (a i).localCost)⟩
  · intro i
    rw [index_eq_card]
    exact Nat.card_pos
  exact fun i => Nat.card_pos

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

