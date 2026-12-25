module

public import GIReduce.LogSquared.Positions.TreeDualPrimary

@[expose] public section

/-!
# The normal primary subgroup and the order of the residual central layer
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

variable {X : I → Type} [∀ i, Group (X i)] (x : ∀ i, H →* X i)
    {p : ℕ} {z : I → ℕ} {g : ∀ i, X i →* G i} (d : ∀ i, Stripped (g i) p (z i))
local notation "N" => MonoidHom.ker (jointRead s f q)

variable [Fintype I] [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (s i).E]
local notation "D" => MonoidHom.ker (strippedRead s f q x d)

theorem residue (hj : ∀ a, q a = 1 → (∀ i, x i a = 1) → a = 1)
    (hf : ∀ i a, g i (x i a) = f i a) :
    IsPGroup p D ∧ D ≤ N ∧
    (N).map (QuotientGroup.mk' D) ≤ center (R ⧸ D) ∧
    Nat.card ((N).map (QuotientGroup.mk' D)) ≤ ∏ i, z i * Nat.card (center (s i).E) := by
  let v (i : I) := (d i).down.comp (x i)
  let u (i : I) := (d i).u
  have hv (i : I) (a : H) : u i (v i a) = f i a := ((d i).agrees _).trans (hf i a)
  refine ⟨primary_joint s f q x d hj,old_le s f q v u hv,
    old_center s f q v u hv (fun i => (d i).projection) (fun i => (d i).central),
    (old_count s f q v u hv).trans ?_⟩
  exact Finset.prod_le_prod fun i _ => Nat.mul_le_mul_right _ (d i).size

omit [∀ i, Group.IsPerfect (s i).E] in
theorem gate_index : (R).index ≤ ∏ i, (s i).K.index := by
  rw [index_ker]
  refine (gate s f).range.card_le_card_group.trans ?_
  rw [Nat.card_pi]
  exact Finset.prod_le_prod fun i _ => (index_eq_card (s i).K).ge

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

