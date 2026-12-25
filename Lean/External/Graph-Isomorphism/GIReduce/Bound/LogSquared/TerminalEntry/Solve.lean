module

public import GIReduce.Bound.LogSquared.TerminalEntry.Descent
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Solver

@[expose] public section

/-!
# Back to a vector pair with polynomial overhead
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
open GI.Vector.Source
variable {n : ℕ} (D : Descent.Denominator N μ)
    (B : SimpleAt R c l t n work calls N μ) (hd : d ≤ n)

def solve (hn : N.Bounds n) (src : Sourced N.action n) (h : μ.ker ≤ N.action.left.ker)
    (y : N.VectorPair) :
    Stage R c l t y.Good (n^7 * (n^257 + work)) (n^6 * calls) := by
  let i := Subframe.root N μ h
  let a := descend D B hd i (Descent.equation y) hn src y.positive (Descent.equation_silent i y)
  refine (a.map (result := y.Good) GI.Vector.Affine.Frame.Clipped.data ?_).widen
    (Nat.mul_le_mul_right _ (Descent.node_count hn)) (Nat.mul_le_mul_right _ hn.dimension)
  exact fun z hz => Descent.equation_good y _ ⟨hz,z.short⟩

end GI.LogSquared.Wide.TerminalEntry
end
