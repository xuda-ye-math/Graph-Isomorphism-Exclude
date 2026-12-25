module

public import GIReduce.Bound.LogSquared.TerminalEntry.AtOrigin
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Grid
public import GIReduce.Bound.LogSquared.VectorRoute.Recover

@[expose] public section

/-!
# Checking the relative grid before invoking a table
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
variable (Z : Y.Grid)

def submit : Dialogue R c l t M.Raw :=
  if h : test D i Y Z = true then
    (T i hz (grid D i Y Z h) (grid_visible D i Y Z h)
      ((grid_measure D i Y Z h hz).trans hc)).body
  else .done none

theorem submit_cost :
    let q := submit T D i hz hc Y Z
    q.localCost f ≤ work ∧ (q.requests f).length ≤ calls := by
  dsimp only [submit]
  split
  · rename_i h
    exact (T i hz _ (grid_visible D i Y Z h) ((grid_measure D i Y Z h hz).trans hc)).priced f
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem submit_exact (hs : M.action.Simple) (h : Y.GoodGrid x.source x.target Z)
    (ok : Checks f (submit T D i hz hc Y Z)) :
    x.Good ((submit T D i hz hc Y Z).run f) := by
  have ht := test_of_good D i Y Z x h
  rw [submit,dite_eq_left ht] at ok ⊢
  have he := (T i hz _ (grid_visible D i Y Z ht)
    ((grid_measure D i Y Z ht hz).trans hc)).exact f ok
  refine ⟨he.1.trans (grid_exact D i Y Z ht hs x h),?_⟩
  rw [Nat.card_eq_fintype_card,← sq]
  exact he.2

end GI.LogSquared.Wide.TerminalEntry
end
