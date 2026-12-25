module

public import Isomorphism.LogSquared.AffineRAM.Leaves

@[expose] public section

/-! # The local transcript of a quotient call followed by a conditional residual call -/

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
namespace Split
variable (E : Simple K j)

variable (x : Positive j) (C : x.M.Cut)

def send (z : Positive j) (a : z.x.Reply) : Bits × Bits :=
  (true :: z.input,output z a)

def Tail (a : (x.quotient C).x.Reply) (l : Script) (y : Bits) : Prop :=
  (a.answer = none ∧ l = [] ∧ y = [false]) ∨
  ∃ (g : GeneratorCoset x.M.G) (e : a.answer = some g)
    (hg : g.solutions = (x.x.quotient C).solutions)
    (r : (x.residual C g hg (a.short g e)).x.Reply),
    l = [send (x.residual C g hg (a.short g e)) r] ∧
      y = output x (x.x.restore C g hg r)

def Fork (l : Script) (y : Bits) : Prop :=
  ∃ (a : (x.quotient C).x.Reply) (b : Script), l = [send (x.quotient C) a] ++ b ∧ Tail x C a b y

def Local (l : Script) (y : Bits) : Prop :=
  (∃ (hs : x.M.action.Simple) (hx : Source x),
    x.M.select x.hn = .inr ⟨hs⟩ ∧
    l = (E.run ⟨x,hs⟩ hx).log.map (GI.LogSquared.Replay.Splice.tag [false]) ∧
    y = (E.run ⟨x,hs⟩ hx).output) ∨
  (∃ C : x.M.Cut, x.M.select x.hn = .inl C ∧ Fork x C l y)

def rule (d : ℕ) : Stack.Rule := fun input log result =>
  ∃ z : Positive j, z.d = d ∧ z.input = input ∧ Local E z log result

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
