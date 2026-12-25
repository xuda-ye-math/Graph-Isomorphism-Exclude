module

public import Isomorphism.LogSquared.FrameRAM.AffineZero
public import Isomorphism.LogSquared.FrameRAM.AffineDelivery

@[expose] public section

/-! # At height zero keep the slice answer and otherwise descend once -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

variable {u : ∀ i, Stacks.Host (G i)}

namespace Frame
variable (h : Frame Γ d u)
include h

variable [∀ i, Finite (G i)]

def Next (Γ : Formula.Context α) (d : ∀ i, Data (M i)) (u : ∀ i, Stacks.Host (G i)) : Prop :=
  ∀ {β : Type} (e : β → α) (c : ∀ i, GeneratorCoset (G (e i)))
    (hc : ∀ i, Data.matched (M (e i)) (c i)),
    (∀ i, 0 < Sections.height (ZMod (p (e i))) (Data.factor (M (e i)))) →
    Homogeneous.Call.View (Γ.reindex e)
      (fun i => (d (e i)).affineJob (c i) (hc i) (u (e i))) →
    Node.Solved (Γ.reindex e)
      (fun i => ((d (e i)).affineJob (c i) (hc i) (u (e i))).node)

variable (r : ∀ i, Stack.Reply (Record.labels (M := M i)))
    (hw : Word Γ (fun i => Solvable.reply (u i).act (r i).answer))
    (next : Next Γ d u)
include hw next

theorem success (c : ∀ i, GeneratorCoset (G i)) (he : ∀ i, (r i).answer = some (c i)) :
    Delivered Γ M u := by
  let ht := fun i => Sections.height (ZMod (p i)) (Data.factor (M i))
  apply Delivered.split (P := fun i => ht i = 0)
    (GI.RAM.First.Quartic.LabelScheme.bit_eq_num (h.band.height h.source) (Num.const Γ 0))
  · let e := @Subtype.val α (fun i => ht i = 0)
    refine ⟨fun i => (d i.val).level (c i.val) (r i.val) (he i.val) i.property,?_⟩
    exact (hw.reindex e).congr fun i => congrArg (Solvable.reply (u i.val).act) (he i.val)
  let e := @Subtype.val α (fun i => ht i ≠ 0)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have v := h.pull inc
  have z : Word Γ (fun i => Solvable.reply (u i).act (some (c i))) :=
    hw.congr fun i => congrArg (Solvable.reply (u i).act) (he i)
  obtain ⟨s,t⟩ := Solvable.parts (fun i => (u i).act) (fun i => some (c i)) h.degree z
  have hc := fun i => Data.match_of_some (c (e i)) (r (e i)) (he (e i))
  have a := v.affine (c := fun i => c (e i)) hc (t.weaken inc) (s.weaken inc)
  exact v.deliver (c := fun i => c (e i)) hc (t.weaken inc)
    (next e _ hc (fun i => Nat.pos_of_ne_zero i.property) a)

end Frame
end Bands

end GI.LogSquared.FrameRAM
end
