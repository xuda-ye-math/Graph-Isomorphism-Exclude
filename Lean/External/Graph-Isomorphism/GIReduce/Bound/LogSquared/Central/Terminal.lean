module

public import GIReduce.Bound.LogSquared.Central.Chain

@[expose] public section

/-!
# Recording that the last row was actually packed

The cell solver receives the endpoint of a successful descent, not
an arbitrary small representation with scalar kernel. In particular it
may use the normal layers encountered during this particular assembly.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}


variable [DecidableEq P]

def Terminal (main : CFSG) (N : Frame.{0,0} p P d) (r : ℕ)
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (B : N.Packing N.initial Chief.tablePower r) : Prop :=
  ∃ A : Pack N.initial Chief.tablePower r,
    (assemble hs hn main r).result = .packed A ∧ A.val = B

def Ends (main : CFSG) (C : Compact N r) : Prop :=
  Terminal main C.val.last.child r C.val.last.simple C.val.last.positive C.val.packed

theorem ends (main : CFSG) (r k : ℕ) (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) (hw : N.action.weight ≤ k) :
    Ends main (build main r k N hs hn hw).result := by
  induction k generalizing N with
  | zero => exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k ih =>
    rw [build]
    dsimp only
    split
    next A h => exact ⟨A,h,rfl⟩
    next C _ =>
      exact ih C.child C.simple C.positive (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))

end GI.LogSquared.Central
