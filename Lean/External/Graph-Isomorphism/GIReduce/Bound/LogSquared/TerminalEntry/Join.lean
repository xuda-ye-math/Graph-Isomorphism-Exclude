module

public import GIReduce.Bound.LogSquared.TerminalEntry.Follow

@[expose] public section

/-!
# The two children share the parent dimension and preserve the source
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
open GI.Vector.Source GI.FiniteAlgebra.Transport
variable {n : ℕ} (i : Subframe N μ M) (x : GI.Vector.Affine.Job M) (Y : M.Cut)

abbrev SimpleAt (R : Frame j) (c : Rules) (l t n work calls : ℕ)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L) :=
  ∀ {M : GI.Vector.Affine.Frame.{0,0} p P d} (i : Subframe N μ M) (x : GI.Vector.Affine.Job M),
    M.Bounds n → Sourced M.action n → 0 < M.dimension → M.action.Simple → i.Silent x →
      Stage R c l t x.Good work calls

variable (hb : M.Bounds n) (hd : d ≤ n) (hx : i.Silent x)
    (D : Descent.Denominator N μ) (B : SimpleAt R c l t n work calls N μ)

def leaf (src : Sourced M.action n) (hp : 0 < M.dimension) (hs : M.action.Simple) :
    Run R c l t n work calls x := by
  let y := B i x hb src hp hs hx
  refine ((y.map (result := x.Exact) M.clip x.clip_good).charge (Descent.node M n)).widen ?_ ?_
  · have hm : 0 < Descent.nodes M.dimension := by unfold Descent.nodes; omega
    exact (Nat.add_le_add_right (node_cost hb hd) work).trans (Nat.le_mul_of_pos_left _ hm)
  exact Nat.le_mul_of_pos_left _ hp

def join (a : Run R c l t n work calls (x.quotient Y))
    (b : Next i x Y R c l t n work calls) : Run R c l t n work calls x := by
  let y := a.bind (result := x.Exact) (follow i x Y hx D b)
  refine (y.charge (Descent.node M n)).widen ?_ ?_
  · rw [← Descent.node_sum Y,Nat.add_mul 1,one_mul,Nat.add_mul]
    exact Nat.add_le_add_right ((node_cost hb hd).trans (Nat.le_add_right _ _)) _
  rw [← Nat.add_mul,Nat.add_comm Y.upper.dimension,Y.sum_eq]

end GI.LogSquared.Wide.TerminalEntry
end
