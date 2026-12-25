module

public import Isomorphism.LogSquared.AffineRAM.Prices

@[expose] public section

/-! # Three branches of an irreducible affine equation -/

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

def translated (v : u.M.V) (he : u.x.origin = some v) : Answer u.toProblem :=
  let y := L.run u o v (u.x.target + v)
  ⟨u.x.finish y.1.answer (y.1.exact.trans (u.x.linear_fiber he).symm),y.2⟩

def decideSeed (hn : u.x.origin = none) : u.x.Reply ⊕ u.x.Seed → Answer u.toProblem
  | .inl y => ⟨y,[]⟩
  | .inr z => L.seeded main u o z (u.x.origin_none hn)

abbrev first (hn : u.x.origin = none) := (u.x.first u.hs (u.x.origin_none hn)).out

def solve : Answer u.toProblem :=
  match he : u.x.origin with
  | some v => L.translated u o v he
  | none => L.decideSeed main u o he (first u he)

theorem bill : Budget K L.depth L.debit L.credit u.d u.N (L.solve main u o).log := by
  rw [solve]
  split
  next v hv => exact L.direct u o v (u.x.target + v)
  next hn =>
    cases first u hn with
    | inl y => exact Budget.empty
    | inr w => exact L.price main u o w (u.x.origin_none hn)

theorem zero (hn : u.x.origin = none) :
    L.solve main u o = L.decideSeed main u o hn (first u hn) := by
  unfold solve
  split
  next v h => cases hn.symm.trans h
  rfl

theorem move (v : u.M.V) (he : u.x.origin = some v) :
    L.solve main u o = L.translated u o v he := by
  unfold solve
  split
  next t h =>
    obtain rfl := Option.some.inj (he.symm.trans h)
    rfl
  next h => cases he.symm.trans h

end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
