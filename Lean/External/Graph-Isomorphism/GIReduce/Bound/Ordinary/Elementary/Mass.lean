module

public import GIReduce.Bound.Ordinary.Elementary.Step

@[expose] public section

/-!
# The product of all large leaf orders fits the original section

Working multiplicatively gives the exact logarithmic charge inequality
without rounding once per leaf. A separate count bound pays one full
large-module threshold per request. Both bounds include repeated calls
and make no correctness assumption about the service.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]

theorem Task.order (q : Task B U k) :
    Nat.card q.leaf.frame.V = B.characteristic U ^ q.mass := by
  rw [Task.mass,Vector.Affine.Large.Leaf.mass,Vector.Affine.Frame.dimension_eq,
    Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod]

theorem Task.large (q : Task B U k) :
    2 ^ ((d+2+Nat.clog 2 (j.single hd).measure)^k) < B.characteristic U ^ q.mass :=
  lt_of_not_ge fun h => q.leaf.wide.not_ge
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)

theorem product (l : List (Task B U k)) :
    (l.map (fun q => Nat.card q.leaf.frame.V)).prod = B.characteristic U ^ mass l := by
  induction l with
  | nil => simp [mass]
  | cons q l ih =>
    rw [List.map_cons,List.prod_cons,q.order,ih,← pow_add]
    rfl

theorem threshold (l : List (Task B U k)) :
    2 ^ (l.length * (d+2+Nat.clog 2 (j.single hd).measure)^k) ≤
      B.characteristic U ^ mass l := by
  induction l with
  | nil => simp [mass]
  | cons q l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,pow_add,mass,List.map_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul q.large.le ih

variable (hb : j.cover.denominator ≤ B.group) (A : AffineSolver d k) (ha : A.Priced b)
    (z : (j.single hd).Pairs) (f : Answers B U k)

theorem power_bound :
    B.characteristic U ^ mass ((step hb A ha z).requests f) ≤ B.width U := by
  rw [step,Query.requests]
  have h₁ : 1 ≤ B.width U := by rw [B.width_eq U v.strict.le]; exact Nat.card_pos
  split
  · exact h₁
  split
  · rename_i a _ h
    let e := Entry.make hb a h
    have he := e.order
    rw [Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod,
      ← e.frame.dimension_eq] at he
    exact (Nat.pow_le_pow_right v.prime.pos (e.queue_mass A ha f)).trans_eq he
  · exact h₁

theorem orders_bound :
    (((step hb A ha z).requests f).map (fun q => Nat.card q.leaf.frame.V)).prod ≤ B.width U :=
  (product _).le.trans (power_bound hb A ha z f)

theorem count_bound :
    ((step hb A ha z).requests f).length * (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (B.width U) :=
  Nat.le_log_of_pow_le (by decide) ((threshold _).trans (power_bound hb A ha z f))

end GI.Faithful.Ordinary.Elementary
