module

public import Isomorphism.LogSquared.AffineRAM.Rule
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-! # Issue the restricted affine problem and multiply its reply on the right -/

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
open GI.RAM.First.Quartic.Inflation.Affine
variable {x : α → Positive j} {C : ∀ i, (x i).M.Cut}
    {l : α → Script} {y : α → Bits}
    {a : ∀ i, ((x i).quotient (C i)).x.Reply}

theorem residual (hx : Word Γ (fun i => (x i).input))
    (hc : Word Γ (fun i => (x i).rowsOf (C i)))
    (g : ∀ i, GeneratorCoset (x i).M.G)
    (hg : ∀ i, (g i).solutions = ((x i).x.quotient (C i)).solutions)
    (hl : ∀ i, (g i).generators.length ≤ Nat.card (x i).P * Nat.card (x i).P)
    (hw : Word Γ (fun i => (Payload.cosetCodec (x i).m).put ((g i).project (x i).u)))
    (r : ∀ i, ((x i).residual (C i) (g i) (hg i) (hl i)).x.Reply) :
    Plays Γ (fun i => [send ((x i).residual (C i) (g i) (hg i) (hl i)) (r i)])
      (fun i => output (x i) ((x i).x.restore (C i) (g i) (hg i) (r i))) := by
  obtain ⟨hn,h⟩ := Problem.read (fun i => (x i).toProblem) hx
  have a := Change.residual_of evaluates h C hc (fun i => (x i).view.faithful) g hg hw
  have b := (Change.parts h g hw).2
  apply Plays.finish (Plays.ask ((Word.bit _ true).append (hn.put.append a))
    (fun i => output ((x i).residual (C i) (g i) (hg i) (hl i)) (r i)))
  intro β f hr
  exact Solvable.shift (fun i => (x (f i)).u)
    (fun i => (listGroup (g (f i)).generators).subtype)
    (fun i => (g (f i)).rep) (fun i => (r (f i)).answer)
    (h.degree.reindex f) (Word.reindex b f) hr

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
