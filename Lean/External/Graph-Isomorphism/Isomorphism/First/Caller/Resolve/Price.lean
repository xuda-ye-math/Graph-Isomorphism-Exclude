module

public import Isomorphism.First.Caller.Resolve.Adapter
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

/-!
# Charging each adapter to its actual occurrence

Powers of a sum dominate sums of powers for a positive exponent.
Consequently the compiler does not add a degree for the number of
calls. The original query charges suffice even with repeated calls.
-/

namespace GI.Graph.FirstPlans.Frame.Resolve

open GI.RAM GI.Tables

theorem sum_cost {X : Type*} (fee volume : X → ℕ) (A e : ℕ) (he : 0 < e)
    (h : ∀ x, fee x ≤ A * volume x ^ e) (xs : List X) :
    (xs.map fee).sum ≤ A * (xs.map volume).sum ^ e := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply (Nat.add_le_add (h x) ih).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) he.ne')

variable {d : ℕ} {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup)
  (hf : w.FaithfulFirst) (C : First.Compress.Routine) (k : ℕ)

theorem compression_cost (qs : List (w.FirstTask h hf r)) :
    (qs.map (fun q => price w h hf q C k)).sum ≤
      (1+coefficient C k) * (qs.map (volume w h hf)).sum ^ (max C.E 1) := by
  refine sum_cost _ _ _ _ (by omega) ?_ qs
  intro q
  have hv : 0 < volume w h hf q :=
    q.val.problem.volume_pos (addAuxiliary (w.firstBase h hf) q.val.extra)
  rw [price,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.one_le_pow _ _ hv)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv (le_max_left _ _)))

theorem volume_charged (g : Answers d) (qs : List (w.FirstTask h hf r)) :
    (qs.map (volume w h hf)).sum ≤
      (qs.map (fun q => (w.firstResolve h hf r q).localCost g)).sum := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (q.val.problem.volume_charge
      (addAuxiliary (w.firstBase h hf) q.val.extra) r.operation g) ih

theorem composite_cost {n a b v z A u e B f : ℕ} (hz : 0 < z) (hv : v ≤ b)
    (hn : n ≤ A * (z+a+v)^e) (hu : u ≤ B * v^f) :
    n+u ≤ (A+B) * (z+(a+b))^(max e f) := by
  have hp : 0 < z+(a+b) := by omega
  rw [Nat.add_mul]
  exact Nat.add_le_add (hn.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
    (by omega : z+a+v ≤ z+(a+b)) _).trans (Nat.pow_le_pow_right hp (le_max_left e f)))))
    (hu.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
      (by omega : v ≤ z+(a+b)) _).trans (Nat.pow_le_pow_right hp (le_max_right e f)))))

end GI.Graph.FirstPlans.Frame.Resolve
