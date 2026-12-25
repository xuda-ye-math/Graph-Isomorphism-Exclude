module

public import Isomorphism.LogSquared.FrameRAM.Dispatch

@[expose] public section

/-! # Bound the generators of every successful internal answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

abbrev eqH (v : Node) : DecidableEq v.H := v.faithful.decidableEq
attribute [local instance] eqH

def short (v : Node) (r : Option (GeneratorCoset v.H)) (ok : answers r = v.solutions) :
    Stack.Reply v.solutions := by
  let _ := Finite.of_injective _ v.faithful
  let D := v.v.domain
  refine ⟨retain D.ρ D.points r,(retain_correct _ _ D.faithful D.covers r).trans ok,?_⟩
  intro c hc
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order (Sift.fastMember_correct D.ρ D.faithful D.points D.covers)
    g.generators).trans (Subgroup.card_le_card_group _)

theorem Solved.shortReply (h : Solved Γ a) (n : Num Γ (fun i => (a i).degree)) :
    ∃ r : ∀ i, Stack.Reply (a i).solutions, Word Γ (fun i => (a i).output (r i).answer) := by
  obtain ⟨r,hr,ok⟩ := h
  refine ⟨fun i => (a i).short (r i) (ok i),?_⟩
  let D := fun i => (a i).v.domain
  let W := fun i => (a i).output (r i)
  have inc : Inclusion Γ (Γ.adjoin W) id := ⟨some,fun _ _ => rfl⟩
  apply hr.letWord
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (a i).act) (fun i => (a i).faithful)
    (fun i => Sift.fastMember (D i).ρ (D i).points)
    (fun i => Sift.fastMember_correct _ (D i).faithful _ (D i).covers) r (n.weaken inc) (Word.input (Γ.adjoin W) none)

end Node

end GI.LogSquared.FrameRAM
end
