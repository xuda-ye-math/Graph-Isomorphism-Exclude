module

public import GIReduce.Bound.LogSquared.TerminalEntry.TableSize
public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries

@[expose] public section

/-!
# Principal transport on the simple sections actually reached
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
abbrev PrincipalAt (R : Frame j) (c : Rules) (l t n work calls : ℕ)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L) :=
  ∀ {M : GI.Vector.Affine.Frame.{0,0} p P d}, Subframe N μ M →
    M.Bounds n → Sourced M.action n → M.action.Simple → 0 < M.dimension →
      Equations.Linear M R c l t work calls

end GI.LogSquared.Wide.TerminalEntry
end
