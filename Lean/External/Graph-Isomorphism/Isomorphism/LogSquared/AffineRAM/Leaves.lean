module

public import Isomorphism.LogSquared.AffineRAM.Reserve
public import GIMachine.Quartic.Affine.Descent.Words
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIReduce.Bound.LogSquared.Affine.Origin
public import Isomorphism.LogSquared.ReplayRAM.SpliceTag
public import Isomorphism.LogSquared.StackRAM.Descend

@[expose] public section

/-! # The single remaining leaf interface in an affine descent -/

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

structure Simple (K : GI.LogSquared.Cyclic.Block) (j : ℕ) where
  l : ℕ
  a : ℕ
  b : ℕ
  run : ∀ u : Leaf j, Chief.FromCover u.M u.N → Answer u.toProblem
  play : ∀ {β : Type} {Δ : Formula.Context β} (u : β → Leaf j)
    (o : ∀ i, Chief.FromCover (u i).M (u i).N), Inputs Δ (fun i => (u i).toProblem) →
    Plays Δ (fun i => (run (u i) (o i)).log) (fun i => (run (u i) (o i)).output)
  priced : ∀ (u : Leaf j) (hu : Chief.FromCover u.M u.N),
    Budget K l a b u.d u.N (run u hu).log

namespace Split
variable (x : Positive j)
abbrev Source := Chief.FromCover x.M x.N

theorem upper (u : Source x) (C : x.M.Cut) : Source (x.quotient C) :=
  GI.LogSquared.Affine.inherits u ((Frame.Source.start x.M).upper C)

theorem lower (u : Source x) (C : x.M.Cut) (g : GeneratorCoset x.M.G)
    (hg : g.solutions = (x.x.quotient C).solutions)
    (hl : g.generators.length ≤ Nat.card x.P * Nat.card x.P) :
    Source (x.residual C g hg hl) :=
  GI.LogSquared.Affine.inherits u ((Frame.Source.start x.M).lower C g.generators)

def output (a : x.x.Reply) := reply x.u a.answer

def selected := GI.RAM.First.Quartic.Inflation.Affine.decision x.M (x.M.select x.hn)

def room := (Reserve.base x.toProblem)^193

theorem fits (a : x.x.Reply) : (output x a).length ≤ room x :=
  (Reserve.reply_bound x.toProblem a).trans
    (Nat.pow_le_pow_right (by have := Reserve.two x.toProblem;omega) (by decide : 29 ≤ 193))

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
