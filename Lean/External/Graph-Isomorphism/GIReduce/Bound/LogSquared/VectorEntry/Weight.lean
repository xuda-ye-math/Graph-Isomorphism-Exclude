module

public import GIReduce.Bound.LogSquared.VectorEntry.Batch

@[expose] public section

/-!
# Separating probe weight from the ordered block comparisons
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

universe n
variable {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x}
    {I α β : Type} {Reply : I → Type} {m : ℕ} {test : β → Prop}

theorem piece_weight (T : Wide.Fragment go β test True m 0 0 0) (f : Inputs R c l t) :
    ((T.visits f).map (fun y => B.weight (B.next x y))).sum ≤ 4 * (m:ℝ)^4 := by
  have h := Branch.sum_scaled (a := 1) (b := 4) (g := fun y => B.weight (B.next x y))
    (h := fun y => B.mass (B.next x y)^4) (T.visits f)
    (fun y => by rw [one_mul]; exact (B.weight_bounds _).2)
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa using T.fourth f True.intro) (by norm_num))

theorem probe_weight (T : Wide.Fragment go β test True m 0 0 0) (f : Inputs R c l t)
    (hm : (2:ℝ) * m ≤ B.mass x) :
    ((T.visits f).map (fun y => B.weight (B.next x y))).sum ≤ B.mass x ^ 4 := by
  refine (piece_weight T f).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 4))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem row_weight (D : Batch go Reply) (f : Inputs R c l t)
    {J : Type} (a : J → I) (L : List J) :
    (((L.map a).flatMap (fun z => (D.piece z).visits f)).map
      (fun y => B.weight (B.next x y))).sum ≤
        4 * (L.map fun i => (D.mass (a i):ℝ)^4).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,mul_add]
    exact add_le_add (piece_weight _ _) ih

end GI.LogSquared.Wide.VectorEntry
end
