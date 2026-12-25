module

public import GIReduce.Bound.LogSquared.TerminalEntry.Scope

@[expose] public section

/-!
# Bounded coset search and the residual large-index problem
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
open GI.Tables
set_option exponentiation.threshold 32768

theorem degree (j : Internal d) (e : ℕ) : d ≤ VectorEntry.size j e :=
  (Cost.extent_degree j e).trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
    (Nat.le_self_pow (by decide : 39 ≠ 0) _))

variable (hn : N.Bounds (VectorEntry.size j e)) (y : N.VectorPair)

include hn in
theorem auxiliary :
    units S.gens (VectorEntry.size j e) + S.units ≤ (VectorEntry.size j e)^32768 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  exact Size.up h₂ (Size.plus h₂ (units_le S.gens hn (S.list_bound hn))
    (S.units_le hn (degree j e))) (by decide)

def success (h : representatives S.gens (VectorEntry.size j e) ≠ []) :
    VectorEntry.TerminalAnswer R c l t ((VectorEntry.size j e)^32768) 0 N y where
  body := .charge (charge S.gens S.solvable_restriction y (VectorEntry.size j e))
    (.done (merge S.gens S.solvable_restriction y h).answer)
  valid _ _ := correct S.gens S.solvable_restriction y h
  localCost _ := by
    rw [Query.localCost,Query.localCost,Nat.add_zero]
    exact priced S.gens S.solvable_restriction y h hn (S.list_bound hn) (degree j e)
  requests _ := Nat.zero_le _

abbrev Large (R : Frame j) (e : ℕ) (c : Rules) (l t work calls : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (C : Split.Cyclic A.top.ker d u), A.LiftList C →
    N.Bounds (VectorEntry.size j e) → GI.Vector.Source.Sourced N.action (VectorEntry.size j e) →
    A.roots.length ≤ (VectorEntry.size j e)^12 →
    Track.Reaches R e A.profile → (VectorEntry.size j e)^12 < (A.cyclicGroup C).index →
    ∀ y : N.VectorPair, VectorEntry.TerminalAnswer R c l t work calls N y

end GI.LogSquared.Wide.TerminalEntry
end
