module

public import GIReduce.Position.Batches.Mixed.Tree
public import GITheory.Position.Budget.Price
public import GITheory.Position.Batches.Mixed.Choose

@[expose] public section

/-!
# From batch estimates to bounds on the actual recursion tree

The number of recursive calls and the full number of requests have
different exponents. The enumeration of all batch elements affects
only the latter.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module BudgetTest

def exponent (t b a l : ℕ) := 2*a + (6*(b+t) + l) + 1

theorem up (k : ℕ) : 2^k + 1 ≤ 2^(k+1) := by
  have h : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem children_le {d t b l : ℕ} (hd : d ≤ b+t) (hl : charge d t ≤ l) :
    Presentation.children d t ≤ 2^(6*(b+t) + l) := by
  rw [Presentation.children,pow_add,pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) d).trans
    (Nat.pow_le_pow_right (by decide) hd)) (Nat.pow_le_pow_right (by decide) hl)

theorem cap_le {d t b : ℕ} (hd : d ≤ b+t) (hs : d ≤ 2^t) :
    Layout.cap d t ≤ 2^(2*t*(b+t)) := by
  unfold Layout.cap
  have h := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hs d)
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← sq,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm _ 2,← Nat.mul_assoc,Nat.mul_comm t 2]
  exact Nat.mul_le_mul_left _ hd

theorem requests_le {d t b l : ℕ} (hd : d ≤ b+t) (hs : d ≤ 2^t) (hl : charge d t ≤ l) :
    Presentation.requests d t ≤ 2^(6*(b+t) + l + 2*t*(b+t) + 2) := by
  have hr : rowLog d t ≤ l := by unfold charge at hl; omega
  have h₁ : 2^charge d t ≤ 2^(2*t*(b+t) + (l+1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : Layout.cap d t * (2^rowLog d t + 1) ≤ 2^(2*t*(b+t) + (l+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (cap_le hd hs) ((up _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hr _)))
  unfold Presentation.requests
  refine (Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) d).trans
    (Nat.pow_le_pow_right (by decide) hd)) (Nat.add_le_add h₁ h₂)).trans ?_
  rw [← pow_mul,← Nat.mul_two,← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Recipe

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t b a l : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (r : Recipe.{u} G ι P F t) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) {good : BoundedNode.{u} G ι P F t → Prop}

structure Profile (r : Recipe.{u} G ι P F t)
    (good : BoundedNode.{u} G ι P F t → Prop) (b a l : ℕ) : Prop where
  count : ∀ z, good z → (r.cover z.val).p.points.length ≤ 2^a
  rows : ∀ z, good z → ∀ B ∈ (r.cover z.val).p.points,
    min z.val.degree b ≤ B.card ∧ B.card ≤ b+t ∧ charge B.card t ≤ l

def Inherited (good : BoundedNode.{u} G ι P F t → Prop) :=
  ∀ z, good z → ∀ w ∈ r.children ops e ht z, good w

theorem limits (p : r.Profile good b a l) (hi : r.Inherited ops e ht good) :
    r.Limits ops e ht good b (2^(2*a + (6*(b+t) + l))) where
  inherit := hi
  drop z hz w hw := by
    obtain ⟨i,q,h,he⟩ := r.child_mem ops e ht z w hw
    rw [he]
    have h₁ := (p.rows z hz _ ((r.cover z.val).p.atRow_mem i)).1
    exact (Nat.add_le_add_left h₁ _).trans (z.val.child_removed _ _ _ _ _)
  branches z hz := by
    rw [pow_add,mul_comm 2 a, pow_mul]
    refine (r.children_count ops e ht z (m := 2^(6*(b+t)+l)) ?_).trans ?_
    · intro B hB
      obtain ⟨_,h₁,h₂⟩ := p.rows z hz B hB
      exact children_le h₁ h₂
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (p.count z hz) _)

variable (z : BoundedNode.{u} G ι P F t)

theorem node_exponent (p : r.Profile good b a l) (hi : r.Inherited ops e ht good)
    (hz : good z) (d : ℕ) (hd : z.val.degree ≤ b*d) :
    r.nodes ops e ht z ≤ 2^(exponent t b a l*d) := by
  rw [pow_mul]
  exact (r.nodes_bound ops e ht z (r.limits ops e ht p hi) hz d hd).trans
    (Nat.pow_le_pow_left (up _) _)

end Recipe
end GI.Position.Batches.Mixed
