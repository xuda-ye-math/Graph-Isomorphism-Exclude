module

public import GIReduce.Bound.LogSquared.TerminalEntry.Grid

@[expose] public section

/-!
# Returning a restricted batch to the current affine group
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
open Terminal.Principal Equations
variable {n bound a b : ℕ} (T : TablesAt R c l t n bound work calls N μ)
    (D : Descent.Denominator N μ) (i : Subframe N μ M) (hz : M.Bounds n)
    (hc : Principal.size.eval (Scales.mk d).P n ≤ bound)
    (Y : M.Restriction) (x : M.VectorPair) (f : Inputs R c l t)

open VectorRoute
variable (B : Linear Y.child R c l t a b)

def recover (hs : M.action.Simple) (fee : ℕ) :
    Linear M R c l t (fee + (M.dimension^2*a + work)) (M.dimension^2*b + calls) where
  run y := .charge fee ((fill Y B y).bind (submit T D i hz hc Y))
  correct y f hf := by
    unfold Checks at hf
    rw [Query.requests,Query.requests_bind] at hf
    rw [Query.run,Query.run_bind]
    exact submit_exact T D i hz hc Y y f _ hs
      (fill_exact Y B y f (fun z hz => hf z (List.mem_append_left _ hz)))
      (fun z hz => hf z (List.mem_append_right _ hz))
  price y f := by
    rw [Query.localCost,Query.requests,Query.localCost_bind,Query.requests_bind,List.length_append]
    have h₁ := fill_price Y B y f hz
    have h₂ := submit_cost T D i hz hc Y f ((fill Y B y).run f)
    exact ⟨Nat.add_le_add_left (Nat.add_le_add h₁.1 h₂.1) fee,Nat.add_le_add h₁.2 h₂.2⟩

end GI.LogSquared.Wide.TerminalEntry
end
