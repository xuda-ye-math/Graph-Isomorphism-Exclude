module

public import Isomorphism.LogSquared.FrameRAM.CascadeBridge

@[expose] public section

/-! # A positive-dimensional child is a single internal request -/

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

variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} (c : ∀ i, Sheet.Descent (x i))

variable (f : α → Policy)

def Issued (Γ : Formula.Context α) (r : α → Root) (b : α → Sheet)
    (a : α → Node) (f : α → Policy) : Prop :=
  ∃ (l : α → List Ticket) (z : ∀ i, Stack.Reply (a i).solutions),
    Stage Γ (fun i => dialogue (f i) (l i)) (fun i => (a i).output (z i).answer) ∧
    ∀ i, Bill (r i) (b i) (l i) [(a i).v.d]

set_option maxHeartbeats 550000 in
theorem child (u : Bridge Γ r b p) (d : Data Γ (fun i => (c i).child (p i)))
    (inj : ∀ i, Function.Injective ((c i).child (p i)).coeffMap)
    (thin : ∀ i, ((c i).child (p i)).Thin)
    (pos : ∀ i, 0 < ((c i).child (p i)).v.d) :
    Issued Γ r b (fun i => (c i).child (p i)) f := by
  obtain ⟨root,j,v,idx,m⟩ := u
  let a := fun i => (c i).child (p i)
  let t := fun i => (j i).trans (Trail.edge (c i) (p i))
  let q := fun i => ticket (r i) (a i) (t i)
  have w : Word Γ (fun i => (q i).arg) :=
    Trail.save (nextMask (p := p) c idx m) d (d.algebra inj)
  have hz : ∀ i, ∃ z : Stack.Reply (a i).solutions, (a i).output z.answer = answer (f i) (q i) :=
    fun i => (f i (q i)).property
  choose z he using hz
  refine ⟨fun i => [q i],z,weaken (ask (t := q) f w) (fun _ => rfl) (fun i => (he i).symm),?_⟩
  intro i lim
  constructor
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    have ok := root.drop i _ _ (v i).ok ((c i).deletes (p i))
    have ht := (v i).bounded.lower (a i) rfl rfl (lim _ (List.mem_singleton_self _)) (inj i)
    have align : (t i).Aligned (r i).L.model ((c i).model (p i)) :=
      (v i).aligned.trans (k := Trail.edge (c i) (p i)) (fun _ => HEq.rfl)
    exact ⟨a i,t i,(c i).model (p i),⟨align,ht,ok,(v i).history.child (c i) (p i) (thin i)⟩,pos i,rfl⟩
  exact le_rfl
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
