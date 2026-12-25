module

public import GITheory.LogSquared.Positions.RankProfile

@[expose] public section

/-!
# Combining a small-index layer with the quotient on one constituent
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Profile
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    {m s d b c w : ℕ}

theorem combine (P : I → Prop) [Fintype (Subtype P)] [Fintype {i // ¬ P i}]
    (hm : 0 < m) (hs : 0 < s) (hw : 12 ≤ w) (hb : Nat.clog 2 b ≤ w)
    (ha : 2 ^ Fintype.card (Subtype P) ≤ m ^ c)
    (hd : ∀ i, P i → Simple.minIndex (T i) ≤ max b (m^2))
    (hl : Profile (fun i : {i // ¬ P i} => T i.val) s c w) :
    Profile T (m*s) c w := by
  have h : 2 ^ Fintype.card I ≤ (m*s)^c := by
    rw [RankThrough.partition P,mul_pow]
    exact Nat.mul_le_mul ha hl.count
  refine ⟨h,fun i => ?_⟩
  by_cases hi : P i
  · exact small (Nat.mul_pos hm hs) hw hb h i
      ((hd i hi).trans (max_le_max le_rfl
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m hs) 2)))
  rw [RankThrough.partition P,mul_assoc,mul_assoc m s w,mul_pow]
  exact Nat.mul_le_mul (ha.trans (Nat.pow_le_pow_right hm (by omega))) (hl.degree ⟨i,hi⟩)

theorem single_layer (hm : 0 < m) (hw : 12 ≤ w) (hb : Nat.clog 2 b ≤ w)
    (ha : 2 ^ Fintype.card I ≤ m ^ c)
    (hd : ∀ i, Simple.minIndex (T i) ≤ max b (m^2)) : Profile T m c w :=
  ⟨ha,fun i => small hm hw hb ha i (hd i)⟩

end Profile

/-- Interface used at every recursive restriction of the matrix action. -/
def ProfileBound (G : Type) [Group G] (d c w : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (p : G →* ∀ i, T i), Surjective p → Profile T d c w

theorem ProfileBound.rank {G : Type} [Group G] {d c w : ℕ} (h : ProfileBound G d c w) :
    RankBound G (d^c) := fun p hp _ => (h p hp).count

end GI.LogSquared.Positions
end

