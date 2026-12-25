module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualStrictBill
public import Isomorphism.LogSquared.FrameRAM.CascadeAfter

@[expose] public section

/-! # Composition of exact answers under a cumulative strict budget -/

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
universe u v
variable {Y : α → Type u} {Z : α → Type v} {f : α → Policy} {c : α → Control}
  {w m n : α → ℕ} {put : ∀ i, Y i → Bits} {out : ∀ i, Z i → Bits}

/-- The return type carries all semantic postconditions. Only the serialized
answer and the list of paid calls enter the executing program. -/
def Paid (Γ : Formula.Context α) (c : α → Control) (w : α → ℕ) (f : α → Policy)
    (m : α → ℕ) {Y : α → Type u} (put : ∀ i, Y i → Bits) : Prop :=
  Yield Γ f put (fun i _ s => StrictBill (c i) (w i) (m i) s)

namespace Paid
theorem done (y : ∀ i, Y i) (h : Word Γ (fun i => put i (y i))) :
    Paid Γ c w f m put := immediate y h (fun _ => StrictBill.empty)

theorem widen (h : Paid Γ c w f m put) (e : ∀ i, m i ≤ n i) : Paid Γ c w f n put := by
  obtain ⟨s,y,b,p⟩ := h
  exact ⟨s,y,b,fun i => (p i).mono (e i)⟩

theorem bind (h : Paid Γ c w f m put)
    (k : ∀ y : ∀ i, Y i, Paid (Γ.adjoin (fun i => put i (y i))) c w f n out) :
    Paid Γ c w f (fun i => m i + n i) out := by
  obtain ⟨s,y,b,p⟩ := h
  obtain ⟨t,z,d,q⟩ := k y
  exact ⟨fun i => s i ++ t i,z,
    weaken (Cascade.bind b d) (fun _ => List.map_append.symm) (fun _ => rfl),
    fun i => (p i).append (q i)⟩

theorem after (h : Paid Γ c w f m put)
    (k : ∀ y : ∀ i, Y i, ∃ z : ∀ i, Z i,
      Word (Γ.adjoin (fun i => put i (y i))) (fun i => out i (z i))) :
    Paid Γ c w f m out := by
  obtain ⟨s,y,b,p⟩ := h
  obtain ⟨z,v⟩ := k y
  exact ⟨s,z,Cascade.after b v,p⟩

theorem split {P : α → Prop} [DecidablePred P] (hp : Num Γ (fun i => bit (P i)))
    (yes : Paid (Γ.reindex (@Subtype.val α P)) (fun i => c i.val) (fun i => w i.val)
      (fun i => f i.val) (fun i => m i.val) (fun i => put i.val))
    (no : Paid (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => c i.val)
      (fun i => w i.val) (fun i => f i.val) (fun i => m i.val) (fun i => put i.val)) :
    Paid Γ c w f m put := branch hp yes no

end Paid
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
