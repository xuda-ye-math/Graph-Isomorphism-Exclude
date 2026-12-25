module

public import GIReduce.Bound.LogSquared.TerminalEntry.Alternatives

@[expose] public section

/-!
# Supplying all simple affine leaves from the same relative table channel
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

open GI.Tables Terminal Equations GI.FiniteAlgebra
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
    {x : GI.Vector.Affine.Job M} {seed : x.Seed} {m : ℕ}

open GI.Vector.Source
variable {n bound a b : ℕ} (D : Descent.Denominator N μ)
    (T : TablesAt R c l t n bound work calls N μ) (fee : ℕ) (main : GI.CFSG)
    (hd : d ≤ n) (hc : width n ^ 14 ≤ bound)
    (i : Subframe N μ M) (x : GI.Vector.Affine.Job M) (hb : M.Bounds n)
    (hs : M.action.Simple) (B : Linear M R c l t a b)

def simpleCase : Stage R c l t x.Good
    (fee + (scanBound (Fintype.card P) + total (width n) a work fee))
    (count (width n) b calls) := by
  refine Stage.charge ?_ fee
  match he : x.origin with
  | some y =>
    exact (translate x B y he).widen
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
  | none =>
    let h := x.origin_none he
    let U := x.first hs h
    let Q := alternative D T fee main hd hc i x hb hs B h U.out
    exact (Q.charge (U.rounds+U.steps)).widen
      (Nat.add_le_add_right (Nat.add_le_add U.length (U.bound.trans
        (Nat.mul_le_mul_right _ U.length))) _) le_rfl

def simple (K : PrincipalAt R c l t n a b N μ) :
    SimpleAt R c l t n
      (fee + (scanBound (Fintype.card P) + total (width n) a work fee))
      (count (width n) b calls) N μ :=
  fun i y hz src hp hy _ => simpleCase D T fee main hd hc i y hz hy (K i hz src hy hp)

end GI.LogSquared.Wide.TerminalEntry
end
