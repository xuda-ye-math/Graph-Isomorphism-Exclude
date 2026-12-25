module

public import GIReduce.Bound.LogSquared.Affine.Cut
public import GIReduce.Bound.Ordinary.Elementary.Step
public import GIReduce.Bound.Ordinary.Elementary.Two

@[expose] public section

/-!
# Repricing the actual affine cut tree

Only spaces of order at most two are solved during construction.
Larger irreducible tasks are returned before any orbit scan.
The selector and the small solver both use polynomial work.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Vector.Affine GI.Vector.Affine.Large GI.Faithful.Inflated
variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d}

def unitCost (d s : ℕ) := (max s d)^40 + 50*(s^12+3)
def funds (d s m : ℕ) := 2 * max 1 m * unitCost d s

theorem double (m : ℕ) : unitCost d s + unitCost d s ≤ funds d s m := by
  rw [← two_mul,funds]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

theorem add (C : N.Cut) :
    funds d s C.upper.dimension + funds d s C.lower.dimension = funds d s N.dimension := by
  have hn : 0 < N.dimension := lt_trans C.upper_pos C.upper_lt
  rw [funds,funds,funds,max_eq_right C.upper_pos,max_eq_right C.lower_pos,max_eq_right hn,
    ← Nat.add_mul,← Nat.mul_add,Nat.add_comm C.upper.dimension,C.sum_eq]

theorem node_bound (h : N.Bounds s) : node N s ≤ unitCost d s := by
  have hc := cut_bound N (h.toEnvelope (k := N.bits) ((Nat.le_succ _).trans
    ((Binary.succ_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))))
  exact Nat.add_le_add hc (Nat.le_mul_of_pos_left _ (by decide))

theorem small_bound (h : N.Bounds s) : 1 + N.orbitFee 2 ≤ unitCost d s := by
  have := h.gens
  unfold Frame.orbitFee unitCost
  omega

variable [DecidableEq P] (x : Job N) (h : N.Bounds s) (f : Service M 0 s)

theorem small (hs : N.bits ≤ (d+2+Nat.clog 2 s)^0) :
    (Plan.small x h M (Two.solver d) (Two.priced d (a := 8) le_rfl) hs).tree.localCost f +
      unitCost d s ≤ funds d s N.dimension := by
  change (1 + N.orbitFee 2) + 0 + _ ≤ _
  rw [Nat.add_zero]
  exact (Nat.add_le_add_right (small_bound h) _).trans (double _)

end GI.LogSquared.Affine.Raw
end
