module

public import Isomorphism.LogSquared.FrameRAM.AlignFilter

@[expose] public section

/-! # Separate failed alignments before requesting any family comparison -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical


namespace Sheet
variable {b : α → Sheet}

variable (main : CFSG) (t : Sheet) (f : ∀ z : t.Hit, TestResult z)

theorem miss (h : t.reply.answer = none) : (t.run main f).answer = none := by
  unfold run
  split
  · rfl
  · grind

theorem good (z : t.Hit) : (t.run main f).answer = ((f z).filtered main).answer := by
  obtain ⟨c,h⟩ := z
  unfold run
  split
  · grind
  · next a ha =>
    obtain rfl := Option.some.inj (ha.symm.trans h)
    rfl

abbrev Live (b : α → Sheet) := {i // (b i).reply.answer ≠ none}
abbrev sourceIndex (b : α → Sheet) : Live b → α := Subtype.val
local notation "e" => (sourceIndex b)

theorem Read.run (h : Read Γ b) (f : ∀ i (z : (b i).Hit), TestResult z)
    (op : ∀ z : ∀ i : Live b, (b (e i)).Hit, Read (Γ.reindex e) (b ∘ e) →
      Word (Γ.reindex e) (fun i => (b (e i)).code (f (e i) (z i)).answer)) :
    Word Γ (fun i => (b i).node.output ((b i).run main (f i)).answer) := by
  apply cases_word (P := fun i => (b i).reply.answer = none)
    (Solvable.absent (fun i => (b i).node.act) _ h.reply)
  · apply (Word.bit _ false).congr
    intro i
    rw [miss main _ _ i.property]
    rfl
  choose c hc using fun i : Live b => Option.ne_none_iff_exists'.mp i.property
  let z : ∀ i : Live b, (b (e i)).Hit := fun i => ⟨c i,hc i⟩
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have r := h.pull inc
  apply (r.filter z (fun i => f (e i) (z i)) main (op z r)).congr
  intro i
  rw [good main _ _ (z i)]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
