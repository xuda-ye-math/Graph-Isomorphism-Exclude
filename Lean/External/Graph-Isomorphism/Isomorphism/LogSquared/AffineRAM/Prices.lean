module

public import Isomorphism.LogSquared.AffineRAM.Budget
public import Isomorphism.LogSquared.AffineRAM.Diagonal

@[expose] public section

/-! # Pay for the ordered square and at most one diagonal comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

namespace Linear
variable (L : Linear K j) (main : GI.CFSG) (u : Leaf j) (o : Origin u) (w : u.x.Seed)

open GI.LogSquared.Affine (exponent width_bound cells)

abbrev depth := max L.l (GI.LogSquared.Affine.exponent j)
abbrev debit := 1 * GI.LogSquared.Affine.exponent j + L.a
abbrev credit := 2 * GI.LogSquared.Affine.exponent j + L.b + 1

theorem price (hn : ¬ Principal u.M.action u.x.f) :
    Budget K L.depth L.debit L.credit u.d u.N (L.seeded main u o w hn).log := by
  let R := GI.LogSquared.Affine.prepare w u.hs hn main
  have h : (Wide.Equations.pairs (size main u w)).length ≤
      LogSquaredBudget (1 * GI.LogSquared.Affine.exponent j) (2 * GI.LogSquared.Affine.exponent j) u.N u.d := by
    rw [Wide.Equations.pairs,List.length_product,List.length_finRange]
    exact (cells u.h R).trans (power (domain_le _ _) (GI.LogSquared.Affine.exponent j))
  have b := Budget.many _ (fun z : Fin (size main u w) × Fin (size main u w) =>
    L.script main u o w z.1 z.2) h (fun z _ => L.priced u o _ _)
  have t : Budget K (GI.LogSquared.Affine.exponent j) 0 0 u.d u.N (L.last main u o w) := by
    unfold last Intersection.log
    split
    · exact Budget.empty
    exact Budget.charge _ (width_bound u.h R)
  exact b.append t

theorem direct (v t : u.M.V) :
    Budget K L.depth L.debit L.credit u.d u.N (L.logs u o v t) :=
  (L.priced u o v t).lift (le_max_left _ _) (Nat.le_add_left _ _)
    ((Nat.le_add_left _ _).trans (Nat.le_succ _))

end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
