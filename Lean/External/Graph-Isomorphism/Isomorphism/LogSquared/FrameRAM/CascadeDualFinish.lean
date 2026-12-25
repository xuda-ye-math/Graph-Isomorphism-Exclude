module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualExit

@[expose] public section

/-! # Skip the entire outer descent when no running coset survives -/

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

theorem finish (b : Boundary Γ g) (u : Prepared Γ (roots g) a j p)
    (f : α → Policy) (large : ∀ i, (a i).z.M < (a i).v.active)
    (r : ∀ i, (a i).Answer) (hr : Word Γ (fun i => (a i).output (r i)))
    (nec : ∀ i, (a i).solutions ⊆ answers (r i))
    (safe : ∀ i z, r i = some z → (a i).safe z) : Settled Γ g a f := by
  unfold Settled
  apply branch (P := fun i => r i = none) (Solvable.absent (fun i => (a i).act) r hr)
  · refine immediate (fun _ => none) (Word.bit _ false) ?_
    intro i
    have t := nec i.val
    rw [i.property] at t
    exact ⟨Set.Subset.antisymm (Set.empty_subset _) t,by simp,Nat.zero_le _⟩
  let e := @Subtype.val α (fun i => r i ≠ none)
  choose c hc using fun i : {i // r i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have v := u.pull inc
  obtain ⟨s,w⟩ := Solvable.parts (fun i => (a (e i)).act) (fun i => some (c i))
    v.localBase.entry.degree ((hr.reindex e).congr fun i => congrArg (a (e i)).output (hc i))
  apply survivor (b.pull inc) v (f ∘ e) (fun i => large (e i)) c s w
    (fun i => safe (e i) (c i) (hc i))
  intro i
  have t := nec (e i)
  rw [hc i] at t
  exact t

theorem compress (u : Prepared Γ (roots g) a j p) (y : Settled Γ g a f) :
    Yield Γ f (Y := fun _ => Bits) (fun _ w => w)
      (fun i w s => w ∈ replies (a i) ∧ (∀ t ∈ s, (g i).legal t) ∧
        debit s ≤ (g i).x.balance (a i)) := by
  obtain ⟨s,r,h,e⟩ := y
  let X := fun i => (a i).output (r i)
  have inc : Inclusion Γ (Γ.adjoin X) id := ⟨some,fun _ _ => rfl⟩
  have v : Solved (Γ.adjoin X) a := ⟨r,Word.input (Γ.adjoin X) none,fun i => (e i).1⟩
  obtain ⟨z,w⟩ := v.shortReply (u.localBase.entry.degree.weaken inc)
  exact ⟨s,_,after h w,fun i => ⟨⟨z i,rfl⟩,(e i).2⟩⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
