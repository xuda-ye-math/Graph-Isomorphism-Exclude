module

public import Isomorphism.LogSquared.AffineRAM.Fork
public import GIMachine.Quartic.Affine.Twisted.Complete
public import Isomorphism.LogSquared.ExplicitRAM.Close

@[expose] public section

/-! # Dispatch by the computed quotient marker and read its actual basis -/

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

def split (z : Positive j) := (selected z).headD false = true

theorem partition (hx : Word Γ (fun i => (x i).input)) :
    Word Γ (fun i => selected (x i)) ∧ Num Γ (fun i => bit (split (x i))) := by
  have h : Word Γ (fun i => selected (x i)) :=
    (Problem.read (fun i => (x i).toProblem) hx).2.select GI.RAM.Quartic.Nonunit.twisted
      (fun i => (x i).hn)
  exact ⟨h,GI.LogSquared.Explicit.Wire.headBit h⟩

theorem onFork (z : Positive j) (l : Script) (y : Bits) (h : Local E z l y) (hs : split z) :
    ∃ C : z.M.Cut, (selected z).drop 1 = z.rowsOf C ∧ Fork z C l y := by
  unfold split selected at hs
  rcases h with ⟨_,_,e,_⟩ | ⟨C,e,m⟩
  · rw [e] at hs
    contradiction
  · exact ⟨C,by unfold selected; rw [e]; rfl,m⟩

theorem onLeaf (z : Positive j) (l : Script) (y : Bits) (h : Local E z l y) (hs : ¬ split z) :
    ∃ (hi : z.M.action.Simple) (u : Source z),
      l = (E.run ⟨z,hi⟩ u).log.map (GI.LogSquared.Replay.Splice.tag [false]) ∧
        y = (E.run ⟨z,hi⟩ u).output := by
  unfold split selected at hs
  rcases h with ⟨hi,u,_,e⟩ | ⟨C,e,_⟩
  · exact ⟨hi,u,e⟩
  · rw [e] at hs
    exact False.elim (hs rfl)

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
