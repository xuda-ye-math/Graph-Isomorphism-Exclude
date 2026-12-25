module

public import GIReduce.Bound.LogSquared.VectorRoute.Recover

@[expose] public section

/-!
# Bounding the chief scans using the actual dimension
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.LogSquaredBudget (sum product power constant)
open GI.LogSquared.Central

/- The temporary exponent only instantiates bounds whose conclusions are
independent of it. No small-dimension solver is applied with this exponent. -/
omit [DecidableEq P] in
private theorem envelope_for_scans (h : N.Bounds n) : N.Envelope N.bits n := by
  exact h.toEnvelope ((Nat.lt_two_pow_self (n := N.bits)).le.trans
    (Nat.pow_le_pow_left (by omega) N.bits))


def setupPower (b : ℕ) := 6 + 6*2 + (b + (12 + (12+(12+1+1))+1)+1) + (6+79) + 1

private theorem accounting {h i j z u : ℕ}
    (hp : i^2 ≤ LogSquaredBudget 0 12 n d)
    (hm : h ≤ LogSquaredBudget 0 6 n d)
    (ht : z ≤ h*h^2) (hc : u ≤ LogSquaredBudget 0 (6+79) n d)
    (hs : j ≤ LogSquaredBudget a b n d) :
    z * (j + (i^2+i^2*(i^2+1))) + u ≤ LogSquaredBudget a (setupPower b) n d := by
  have hr := sum hp (product hp (sum hp (constant 1 n d)))
  have hz := sum (product (ht.trans (product hm (power hm 2))) (sum hs hr)) hc
  simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at hz
  exact hz

theorem survey_charge (h : N.Bounds n) (L : Survey.Ledger N k N.dimension) :
    Survey.setup L ≤ LogSquaredBudget Affine.setupA (setupPower Affine.setupB) n d := by
  have hh := envelope_for_scans h
  have hm := h.dimension.trans ((Nat.pow_le_pow_left (Nat.le_add_right n 2) _).trans
    (GI.LogSquared.Exact.ordinary n d 6))
  have hc := L.bound.trans (product hm (Survey.limit hh))
  exact accounting (pointSquare hh) hm L.tally.bound hc (Affine.setup_bound hh)

end GI.LogSquared.Wide.VectorRoute
end
