module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackLists

@[expose] public section

/-! # Reject only unequal ranks and pass both computed matrices to the equal-rank call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
variable {t : α → Task} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Module (ZMod (p i)) (t i).V]
    {a : ∀ i, Coordinates (ZMod (p i)) (t i).V}

def EqualCalls (Γ : Formula.Context α) (t : α → Task)
    {p : α → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Module (ZMod (p i)) (t i).V]
    (a : ∀ i, Coordinates (ZMod (p i)) (t i).V) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ eq : ∀ i, (t (e i)).same, Num Δ (fun i => (t (e i)).left.1) →
      Word Δ (fun i => Elimination.rows (a (e i)).tests (columns (t (e i)).first)) →
      Word Δ (fun i => Elimination.rows (a (e i)).tests (columns ((t (e i)).second (eq i)))) →
      Word Δ (fun i => Solvable.reply (t (e i)).act ((t (e i)).call (eq i)).answer)

theorem Lists.read (h : Lists Γ t a) (solve : EqualCalls Γ t a) :
    Word Γ (fun i => (t i).word) := by
  obtain ⟨r,s⟩ := h.ranks
  let P := fun i => (t i).same
  apply cases_word (P := P) (bit_eq_num r s)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have v : Lists (Γ.reindex e) (fun i => t (e i)) (fun i => a (e i)) :=
      ⟨h.left.weaken inc,h.right.weaken inc⟩
    obtain ⟨x,y⟩ := v.frames (fun i => i.property)
    exact (solve inc (fun i => i.property) (r.weaken inc) x y).congr fun i =>
      ((t i.val).compare i.property).symm
  · exact (Word.bit _ false).congr fun i => ((t i.val).reject i.property).symm

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
