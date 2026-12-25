module

public import GIReduce.LogSquared.Positions.TreeDualOldCard

@[expose] public section

/-!
# The common kernel embeds in the product of the discarded primary groups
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

def strippedRead := oldRead s f q (fun i => (d i).down.comp (x i))

theorem primary_joint [Fintype I] (hj : ∀ a, q a = 1 → (∀ i, x i a = 1) → a = 1) :
    IsPGroup p (strippedRead s f q x d).ker := by
  intro a
  have ha := (old_iff s f q (fun i => (d i).down.comp (x i)) a.val).mp a.property
  have h (i : I) : ∃ k : ℕ, x i a.val.val ^ (p^k) = 1 := by
    obtain ⟨k,hk⟩ := (d i).primary ⟨_,ha.2 i⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  choose k hk using h
  refine ⟨∑ i, k i,Subtype.ext (Subtype.ext ?_)⟩
  change a.val.val ^ (p ^ ∑ i, k i) = 1
  apply hj
  · rw [map_pow,ha.1,one_pow]
  intro i
  rw [map_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (orderOf_dvd_of_pow_eq_one (hk i)).trans
    (pow_dvd_pow p (Finset.single_le_sum (f := k) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

