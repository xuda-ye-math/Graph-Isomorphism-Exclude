module

public import Isomorphism.LogSquared.AffineRAM.Install
public import Isomorphism.LogSquared.ProjectedRAM.Solve
public import GIReduce.Bound.LogSquared.Affine.Simple
public import GIMachine.Quartic.Affine.Seed.Grid

@[expose] public section

/-! # Ordinary vector transport on the same cover as the affine leaf -/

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

abbrev Origin (u : Leaf j) := Chief.FromCover u.M u.N

abbrev reading (Γ : Formula.Context α) (u : α → Leaf j) :=
  Inputs Γ (fun i => (u i).toProblem)

abbrev vector (u : Leaf j) := Elimination.row u.M.coords.tests

theorem Inputs.data {u : α → Leaf j} (h : reading Γ u) :
    GI.RAM.First.Quartic.Inflation.Affine.Data Γ (M := fun i => (u i).M)
      (fun i => (u i).u) (fun i => (u i).x) := (Problem.read _ h.payload).2

theorem Inputs.change {u : α → Leaf j} (h : reading Γ u)
    {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    reading Δ (fun i => u (e i)) :=
  ⟨h.degree.pull e r he,h.scale.pull e r he,h.payload.pull e r he⟩

structure Linear (K : GI.LogSquared.Cyclic.Block) (j : ℕ) where
  l : ℕ
  a : ℕ
  b : ℕ
  run : ∀ u : Leaf j, Origin u → ∀ v t, LinearAnswer u.M v t × Script
  play : ∀ {β : Type} {Δ : Formula.Context β} (u : β → Leaf j)
    (o : ∀ i, Origin (u i)), reading Δ u → ∀ v t : ∀ i, (u i).M.V,
    Word Δ (fun i => vector (u i) (v i)) → Word Δ (fun i => vector (u i) (t i)) →
    Plays Δ (fun i => (run (u i) (o i) (v i) (t i)).2)
      (fun i => reply (u i).u (run (u i) (o i) (v i) (t i)).1.answer)
  priced : ∀ (u : Leaf j) (o : Origin u) v t,
    Budget K l a b u.d u.N (run u o v t).2

namespace Linear
variable (L : Linear K j) (main : GI.CFSG) (u : Leaf j) (o : Origin u)

abbrev entry (v t : u.M.V) := (L.run u o v t).1
abbrev logs (v t : u.M.V) := (L.run u o v t).2

def marked (w : u.x.Seed) : Marked.Source where
  p := u.p
  d := u.d
  m := u.m
  P := u.P
  N := u.M
  act := u.u
  view := u.view
  x := u.x
  w := w

variable (w : u.x.Seed)
abbrev size := ((marked u w).orbit main).points.length
abbrev rows := (marked u w).rows main
abbrev grid := (rows main u w).grid (L.entry u o)
abbrev script (a b : Fin (size main u w)) :=
  L.logs u o ((rows main u w).source a) ((rows main u w).target b)
def batch := (Wide.Equations.pairs (size main u w)).flatMap (fun z => L.script main u o w z.1 z.2)

end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
