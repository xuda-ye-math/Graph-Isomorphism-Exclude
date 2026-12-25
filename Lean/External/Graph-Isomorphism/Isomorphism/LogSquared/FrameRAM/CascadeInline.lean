module

public import Isomorphism.LogSquared.FrameRAM.CascadeYield

@[expose] public section

/-! # Omit zero-dimensional calls and pay for each positive occurrence -/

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

theorem issue (f : α → Policy) (u : Bridge Γ r b p)
    (d : Data Γ (fun i => (c i).child (p i)))
    (inj : ∀ i, Function.Injective ((c i).child (p i)).coeffMap)
    (thin : ∀ i, ((c i).child (p i)).Thin) :
    Issued Γ r b (fun i => (c i).child (p i)) f := by
  let a := fun i => (c i).child (p i)
  change Yield Γ f (Y := fun i => Stack.Reply (a i).solutions)
    (fun i z => (a i).output z.answer) (fun i _ l => Bill (r i) (b i) l [(a i).v.d])
  apply branch (bit_isZero d.dimension)
  · let e := @Subtype.val α (fun i => (a i).v.d = 0)
    have k : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    obtain ⟨y,w⟩ := ((d.pull k).null (fun i => i.property)).shortReply (d.degree.weaken k)
    exact immediate y w (fun _ => Bill.empty)
  let e := @Subtype.val α (fun i => (a i).v.d ≠ 0)
  have k : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact child (b := b ∘ e) (x := fun i => x (e i)) (p := fun i => p (e i))
    (fun i => c (e i)) (f ∘ e) (u.pull k) (d.pull k) (fun i => inj (e i))
    (fun i => thin (e i)) (fun i => Nat.pos_of_ne_zero i.property)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
