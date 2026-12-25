module

public import GIReduce.LogSquared.Tables.Ends

@[expose] public section

/-!
# Executable linear descent with a precise failure certificate

If no chain is returned, one obtains an actual subgroup in a dimension
no larger than the starting one. The subgroup has large order and
index, and fails the parabolic test in every coordinate system.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

structure Obstruction (F : Type) [Field F] (n cap B r : ℕ) where
  dim : ℕ
  le : dim ≤ cap
  action : RightAction SL(dim,F) (Fin n)
  point : Fin n
  width : (Nat.card F ^ dim)^2 ≤ B
  largeIndex : B < (action.stabilizer point).index
  largeOrder : (action.stabilizer point).index ^ r < Nat.card SL(dim,F)
  misses : ∀ z : Frame F dim, ¬ Frame.fits action point z

variable [Finite F] [DecidableEq F] {cap : ℕ}

def reduce (s : CoverTable F) (hr : 4 ≤ r) (i : Fin n) {m : ℕ} (hm : m ≤ cap)
    (hw : (Nat.card F ^ m)^2 ≤ B) (τ : RightAction SL(m,F) (Fin n)) :
    Except (Obstruction F n cap B r) (Refinement τ i B ((τ.stabilizer i).index^r)) :=
  let D := specialList s m
  if hi : orbitIndex D τ i ≤ B then
    .ok (oneStep D τ i (by omega) hi)
  else if ho : D.elements.length ≤ orbitIndex D τ i ^ r then
    .ok (allSteps s τ i hw ho)
  else
    match hx : Frame.search τ i s with
    | none =>
      .error ⟨m,hm,τ,i,hw,
        (lt_of_not_ge hi).trans_eq (orbitIndex_eq D τ i),
        by
          have h := lt_of_not_ge ho
          rw [orbitIndex_eq] at h
          exact h.trans_eq (special s m).length,
        fun z => Frame.miss τ i z s hx⟩
    | some z =>
      let hw' := (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.card_pos (α := F))
        z.smaller_dim.le) 2).trans hw
      match reduce s hr i (z.smaller_dim.le.trans hm) hw' (Frame.residual τ z) with
      | .error err => .error err
      | .ok C => .ok (Frame.use τ i z s (Frame.success τ i z s hx) hr hw C)
termination_by m
decreasing_by exact z.smaller_dim

omit [DecidableEq F] in
theorem Obstruction.dimension (o : Obstruction F n cap B r) : 2*r < o.dim := by
  have hi := Nat.card_le_card_of_injective
    (fun g : SL(o.dim,F) => g.val) (fun _ _ e => Subtype.ext e)
  rw [Matrix.card_matrix,Nat.card_fin] at hi
  by_contra! h
  have hx := Nat.mul_le_mul_left o.dim h
  apply o.largeOrder.not_ge
  apply hi.trans
  apply le_trans (Nat.pow_le_pow_right Nat.card_pos hx)
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (o.width.trans o.largeIndex.le) _

end GI.LogSquared.Star.Linear
