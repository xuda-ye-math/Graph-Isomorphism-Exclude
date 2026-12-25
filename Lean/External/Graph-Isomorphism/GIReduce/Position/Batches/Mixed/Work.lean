module

public import GIReduce.Position.Batches.Mixed.Limits

@[expose] public section

/-!
# Summing requests, including restoration

Count the subgroup computation and linear queries made after relaxation only when
the computed relaxation is nonempty. An occurrence of an intersection
or a linear query counts once here. The bit cost of its implementation
is a separate obligation.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t b a l s : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]

namespace Node

variable (N : Node.{u} G ι P F t) (ops : Operations.{u} P F) (ht : 0 < t)
  (hd : N.degree ≤ 2^t)

local instance : DecidableEq N.L := N.R.actualEq

def finishing : Option (GeneratorCoset N.L) → ℕ
  | none => 0
  | some g => ((N.restorePlan ht hd g).requests ops.linear).length + 1

omit [DecidableEq F] [Finite F] in
theorem finishing_count (a : Option (GeneratorCoset N.L)) :
    N.finishing ops ht hd a ≤ 2^(245*N.degree+1) := by
  cases a with
  | none => exact Nat.zero_le _
  | some g =>
    exact (Nat.add_le_add_right (N.restorePlan_size ops ht hd g).1 1).trans (up _)

end Node

def workExponent (t b a l s : ℕ) := exponent t b a l + 2*t*(b+t) + 245*s + 10

namespace Recipe

variable (r : Recipe.{u} G ι P F t) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) {good : BoundedNode.{u} G ι P F t → Prop}
  (z : BoundedNode.{u} G ι P F t)

def work : ℕ :=
  let C := r.cover z.val
  let a := z.val.relaxed C (r.basis z.val C) (r.next ops e ht z) e
  (r.trace ops e ht z).length + z.val.finishing ops ht z.property a

theorem work_bound (p : r.Profile good b a l) (hz : good z) (hd : z.val.degree ≤ s) :
    r.work ops e ht z ≤ 2^workExponent t b a l s := by
  let q := 6*(b+t) + l + 2*t*(b+t) + 2
  have h : (r.trace ops e ht z).length ≤
      2^(2*a + q) + 2^(20*z.val.degree+7) := by
    refine (r.trace_count ops e ht z (m := 2^q) ?_).trans ?_
    · intro B hB
      obtain ⟨_,h₁,h₂⟩ := p.rows z hz B hB
      exact requests_le h₁ ((Finset.card_le_univ B).trans z.property) h₂
    · rw [pow_add 2 (2*a) q,mul_comm 2 a,pow_mul 2 a 2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (p.count z hz) _)) _
  let m := exponent t b a l + 2*t*(b+t) + 245*s + 8
  have h₁ : 2^(2*a + q) ≤ 2^m := Nat.pow_le_pow_right (by decide)
    (by unfold m exponent q; omega)
  have h₂ : 2^(20*z.val.degree+7) ≤ 2^m := Nat.pow_le_pow_right (by decide)
    (by unfold m; omega)
  have h₃ : 2^(245*z.val.degree+1) ≤ 2^m := Nat.pow_le_pow_right (by decide)
    (by unfold m; omega)
  unfold work
  dsimp only
  refine (Nat.add_le_add (h.trans (Nat.add_le_add h₁ h₂))
    ((z.val.finishing_count ops ht z.property _).trans h₃)).trans ?_
  change 2^m + 2^m + 2^m ≤ 2^(m+2)
  rw [pow_add 2 m 2]
  omega

theorem total_work (p : r.Profile good b a l) (hi : r.Inherited ops e ht good)
    (hs : ∀ w, good w → w.val.degree ≤ s) (hz : good z) (d : ℕ) (hd : z.val.degree ≤ b*d) :
    r.total ops e ht (r.work ops e ht) z ≤ 2^(exponent t b a l*d + workExponent t b a l s) := by
  rw [pow_add,pow_mul]
  exact (r.total_bound ops e ht _ z (r.limits ops e ht p hi)
    (fun w hw => r.work_bound ops e ht w p hw (hs w hw)) hz d hd).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (up _) _))

end Recipe
end GI.Position.Batches.Mixed
