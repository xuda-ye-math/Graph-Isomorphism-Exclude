module

public import GITheory.Table.Label.Scheme

@[expose] public section

/-!
# Sparse recursion with a cubic multiplicative budget

The row expansion follows the product of transversal lengths along one
path. At an index I split the areas contribute at most I² and the third
power pays for the current node. The additive active-set budget covers
both recursive levels of a grouping step.
-/

namespace GI.Tables.Label.Scheme

variable {H : Type} [Group H] {M K : Subgroup H} {D : Scheme H M K} {a b : ℕ}

theorem Fits.bounds (h : D.Fits a b) :
    1 ≤ a ∧ 1 ≤ b ∧ D.expansion ≤ b ∧ D.nodes ≤ b ^ 3 * (2 * a - 1) := by
  induction h with
  | point p ha hb =>
    exact ⟨ha,hb,hb,Nat.mul_pos (Nat.pow_pos hb) (by omega)⟩
  | @group M N K e le l r a c b _ _ ih₁ ih₂ =>
    obtain ⟨ha,hb,h₁,h₁'⟩ := ih₁
    obtain ⟨hc,_,h₂,h₂'⟩ := ih₂
    refine ⟨by omega, hb, max_le h₁ h₂, ?_⟩
    have he : 2 * (a+c) - 1 = 1 + ((2*a-1) + (2*c-1)) := by omega
    rw [nodes, he, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hb) (Nat.add_le_add h₁' h₂')
  | @refine M K P Q e child a b t hi he _ ih =>
    obtain ⟨ha,ht,h₁,h₂⟩ := ih
    have hx := e.valid.positive
    have hb := (Nat.mul_pos hx ht).trans_le he
    refine ⟨ha,hb,(Nat.mul_le_mul_left _ h₁).trans he,?_⟩
    let i := e.reps.length
    have hz : 1 ≤ i ^ 2 * child.nodes := Nat.mul_pos (Nat.pow_pos hx) child.nodes_pos
    calc
      _ ≤ i ^ 2 * child.nodes + i ^ 2 * child.nodes := Nat.add_le_add_right hz _
      _ = 2 * (i ^ 2 * child.nodes) := (Nat.two_mul _).symm
      _ ≤ i * (i ^ 2 * child.nodes) := Nat.mul_le_mul_right _ hi
      _ = i ^ 3 * child.nodes := by rw [← Nat.mul_assoc, ← Nat.pow_succ']
      _ ≤ i ^ 3 * (t ^ 3 * (2 * a - 1)) := Nat.mul_le_mul_left _ h₂
      _ = (i * t) ^ 3 * (2 * a - 1) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ b ^ 3 * (2 * a - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)

theorem Fits.weight {w : ℕ} (h : D.Fits a (2 ^ w)) :
    D.expansion ≤ 2 ^ w ∧ D.nodes ≤ 2 ^ (3 * w) * (2 * a - 1) := by
  have he := h.bounds.2.2
  rwa [Nat.mul_comm 3 w, Nat.pow_mul]

end GI.Tables.Label.Scheme
