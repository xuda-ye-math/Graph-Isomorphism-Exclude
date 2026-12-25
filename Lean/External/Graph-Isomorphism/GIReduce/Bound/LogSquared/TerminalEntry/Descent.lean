module

public import GIReduce.Bound.LogSquared.TerminalEntry.Join

@[expose] public section

/-!
# Affine descent with a source on every reached simple section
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

def descend {M : GI.Vector.Affine.Frame.{0,0} p P d}
    (i : Subframe N μ M) (x : GI.Vector.Affine.Job M) (hb : M.Bounds n)
    (src : Sourced M.action n) (hp : 0 < M.dimension) (hx : i.Silent x) :
    Run R c l t n work calls x := by
  match M.select hp with
  | .inr hs => exact leaf i x hb hd hx B src hp hs.down
  | .inl Y =>
    exact join i x Y hb hd hx D
      (descend (i.upper Y) (x.quotient Y) (hb.upper Y) (src.upper Y)
        Y.upper_pos (i.upper_silent x hx Y))
      fun b hshort ht hv =>
        descend (i.lower Y b.generators ht) (x.checkedResidual Y b hv)
          (hb.lower Y b.generators hshort) (src.lower Y b.generators)
          Y.lower_pos (i.lower_silent x hx Y b ht hv)
termination_by M.dimension
decreasing_by
  · exact Y.upper_lt
  · exact Y.lower_lt

end GI.LogSquared.Wide.TerminalEntry
end
