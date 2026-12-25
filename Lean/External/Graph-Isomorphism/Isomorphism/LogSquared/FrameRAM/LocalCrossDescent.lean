module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossSolve
public import Isomorphism.LogSquared.FrameRAM.LocalCrossAuthorize
public import Isomorphism.LogSquared.FrameRAM.LocalCrossBasis
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutReaders
public import Isomorphism.LogSquared.FrameRAM.CascadeDualWideStop

@[expose] public section

/-! # Close the active-size branch with the paid comparison routine -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed
open GI.Service Support
variable {g : α → Control} {N : α → ℕ}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}
  {d : stock g a} (h : Retained Γ g a j p d)
  (main : CFSG) (cv : CoverFacts) (pro : ∀ i, Scope.Supply (g i) (N i))
  (gap : ∀ i, (a i).StrictInput)

include h main cv pro gap in
theorem taller (kernel : Comparison.Kernel) (hn : Num Γ N)
    (big : ∀ i, 130*(g i).x.W < (a i).v.active) (f : α → Policy) : Settled Γ g a f := by
  obtain ⟨b,k⟩ := (requested h main cv pro gap).listed
  exact k.solve (fun i => (pro i).cap) h.ring hn (authorised h main cv pro gap big)
    h.pos (inheritedThin h main cv pro gap) kernel (fun _ => rfl) (fun _ => rfl) h.price f

theorem descend (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (kernel : Comparison.Kernel) : Scope.Descent := by
  intro β Δ g N hn access γ Ω e inc v j p d t _ gap f
  unfold Settled
  apply branch t.low
  · let a := @Subtype.val γ (fun i => (v i).v.active ≤ 130*(g (e i)).x.W)
    have k : Inclusion Ω (Ω.reindex a) a := ⟨id,fun _ _ => rfl⟩
    exact (t.pull k).stop main cv pol (fun i => i.property) (f ∘ a)
  let a := @Subtype.val γ (fun i => ¬ (v i).v.active ≤ 130*(g (e i)).x.W)
  have k : Inclusion Ω (Ω.reindex a) a := ⟨id,fun _ _ => rfl⟩
  exact taller (t.pull k) main cv (fun i => access (e (a i))) (fun i => gap (a i)) kernel
    ((hn.weaken inc).weaken k) (fun i => Nat.lt_of_not_ge i.property) (f ∘ a)
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
