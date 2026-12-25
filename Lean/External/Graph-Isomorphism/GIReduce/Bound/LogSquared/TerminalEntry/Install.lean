module

public import GIReduce.Bound.LogSquared.TerminalEntry.Threshold

@[expose] public section

/-!
# Pay for the search on both sides of the cutoff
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
open Track.Cost Focused
set_option exponentiation.threshold 32768

def exponent (e : ℕ) := Track.Child.sizePower e * 10 * 39 * 32768

theorem paid (j : Internal d) (e : ℕ) :
    (VectorEntry.size j e)^32768 ≤ workFee j (exponent e) :=
  LogSquaredBudget.power (LogSquaredBudget.power
    (LogSquaredBudget.power (extent_paid j e) 10) 39) 32768

variable {b m a : ℕ} {r : GI.Tables.Rates}
theorem room (hb : exponent e ≤ b) :
    (VectorEntry.size j e)^32768 + workFee j (Hierarchy.exponent r w b) ≤
      workFee j (Hierarchy.comparisonWork r e w a b) := by
  let z := Hierarchy.exponent r w b
  have hi : max (w+2) b ≤ z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have ho : exponent e ≤ z := hb.trans ((le_max_right _ _).trans hi)
  have hx : z ≤ Early.exponent e z := (le_max_right _ _).trans (le_max_right _ _)
  have h : exponent e + z + 1 ≤ Hierarchy.comparisonWork r e w a b := by
    apply le_trans _ (le_max_left _ _)
    change _ ≤ Early.exponent e z * 13
    omega
  exact (LogSquaredBudget.sum (paid j e)
    (le_refl (LogSquaredBudget z z j.measure d))).trans (embed ((Nat.le_succ _).trans h) h)

def install (packet : Large R e c l t work calls)
    (hp : (VectorEntry.size j e)^32768 + work ≤ m) :
    VectorEntry.TerminalService R e c l t m calls := by
  intro p u w v _ P _ _ N A C S hn src hr path y
  by_cases h : representatives S.gens (VectorEntry.size j e) = []
  · let D := packet N A C S hn src hr path ((empty S.gens h).trans_eq S.index_eq) y
    exact {
      body := .charge (units S.gens (VectorEntry.size j e) + S.units) D.body
      valid := D.valid
      localCost := fun f => (Nat.add_le_add (auxiliary S hn) (D.localCost f)).trans hp
      requests := D.requests }
  · let D := success (R := R) (c := c) (l := l) (t := t) S hn y h
    exact {
      body := D.body
      valid := D.valid
      localCost := fun f => (D.localCost f).trans ((Nat.le_add_right _ _).trans hp)
      requests := fun f => (D.requests f).trans (Nat.zero_le _) }

end GI.LogSquared.Wide.TerminalEntry
end
