module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualTail
public import Isomorphism.LogSquared.FrameRAM.CascadeSweep

@[expose] public section

/-! # After the strict comparison shift back and restore the full kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

theorem survivor (b : Boundary Γ g) (u : Prepared Γ (roots g) a j p) (f : α → Policy)
    (large : ∀ i, (a i).z.M < (a i).v.active)
    (z : ∀ i, GeneratorCoset (a i).H)
    (hz : PermList Γ (fun i => (z i).generators.map (a i).act))
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep))
    (ok : ∀ i, (a i).safe (z i)) (nec : ∀ i, (a i).solutions ⊆ (z i).solutions) :
    Settled Γ g a f := by
  have h : Entry Γ a (orders j) := u.localBase.entry
  obtain ⟨w,q,s,xw,_,le,eq,xs⟩ :=
    h.candidate z u.localBase.points (h.spans u.scale) (fun _ => rfl) hz ok
  let K := fun i => (q i).group
  have c := residual (g := g) z K s u (h.descend z K s hr xs).toData
  obtain ⟨l,r,t,good⟩ := b.strict (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ c large
    (fun i => tailStrict _ _ (q i) (s i)) f
  let X := fun i => ((a i).tailNode (z i) (K i) (s i)).output (r i)
  have inc : Inclusion Γ (Γ.adjoin X) id := ⟨some,fun _ _ => rfl⟩
  refine ⟨l,fun i => (a i).returnAnswer (z i) (w i) (K i) (r i),?_,?_⟩
  · intro β Δ e sub
    exact after (w := X) t (returnWord z w K r (h.degree.weaken inc)
      (xw.weaken inc) (hr.weaken inc) (Word.input (Γ.adjoin X) none)) sub
  intro i
  exact ⟨(a i).restored (z i) (w i) (K i) (r i) (le i) (eq i) (nec i)
    ((good i).1.trans ((a i).tailSolutions _ _ _)),(good i).2⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
