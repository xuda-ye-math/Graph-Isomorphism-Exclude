module

public import GIMachine.Quartic.Affine.Inspect.Branches
public import GIMachine.Quartic.Affine.FieldStep.Record
public import GIMachine.Quartic.Affine.LabelStep.Result

@[expose] public section

/-!
# Uniform layer inspection

A visible center gives the label count. Only the one-label branch
needs a comparison with the commutant. Every strict branch computes
its own child record in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Inspect

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

namespace Ready

variable {α : Type} {Γ : Context α} {z : α → Layer} (h : Ready Γ z)

include h

theorem field [∀ a, Subsingleton (Label (z a).B)] (hc : ∀ a, ¬ (z a).central) :
    Word Γ (fun a => (z a).result) := by
  have hg := h.data.centerGens (fun a => (z a).view) (fun a => (z a).l) h.list
  have r := Principal.fieldStep (B := fun a => (z a).B) h.data (fun a => (z a).view)
    (fun a => (z a).hd) (fun a => (z a).field) (fun a => (z a).strict (hc a))
    (fun a => (z a).hs) (fun a => (z a).hn) (fun a => (z a).c) hg
  exact ((Word.bit Γ true).append r.write).congr fun a => ((z a).field_result (hc a)).symm

theorem unique [∀ a, Subsingleton (Label (z a).B)] :
    Word Γ (fun a => (z a).result) := by
  apply Image.cases_word (P := fun a => (z a).central) h.central
  · exact (Word.bit _ false).congr fun a => ((z a.val).equal_result a.property).symm
  · exact (h.reindex Subtype.val).field (fun a => a.property)

theorem split [∀ a, Nontrivial (Label (z a).B)] :
    Word Γ (fun a => (z a).result) := by
  have r := Principal.labelStep (B := fun a => (z a).B) h.data (fun a => (z a).view)
    (fun a => (z a).hd) (fun a => (z a).first) (fun a => (z a).hle)
    (fun a => (z a).hs) (fun a => (z a).hn) h.visible.cardinal h.first
  exact ((Word.bit Γ true).append r.write).congr fun a => (z a).label_result.symm

theorem inspect : Word Γ (fun a => (z a).result) := by
  let P := fun a => Subsingleton (Label (z a).B)
  apply Image.cases_word (P := P) h.small
  · have : ∀ a : Subtype P, Subsingleton (Label (z a.val).B) := fun a => a.property
    exact (h.reindex Subtype.val).unique
  · have : ∀ a : {a // ¬P a}, Nontrivial (Label (z a.val).B) :=
      fun a => not_subsingleton_iff_nontrivial.mp a.property
    exact (h.reindex Subtype.val).split

end Ready

theorem inspectLayer : Principal.Inspects := by
  intro α Γ p d m _ P _ _ M u x h v l _ hl hs hn
  let z : α → Layer := fun a =>
    { p := p a, d := d a, P := P a, M := M a, m := m a, u := u a, view := v a,
      x := x a, l := l a, hs := hs a, hn := hn a }
  exact Ready.inspect (z := z) ⟨h,hl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Inspect
