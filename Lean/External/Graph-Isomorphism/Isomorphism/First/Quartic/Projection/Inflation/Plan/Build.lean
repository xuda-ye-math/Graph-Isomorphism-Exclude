module

public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Space
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Select

@[expose] public section

/-!
# A generator formula for the complete plan

The full-group test is made on each pass. Only a strict interval
enters the atom search. The final word keeps the terminal generators
first and the saved rows in their order of use by the walk.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Plan

open Formula First GI.Faithful GI.Faithful.Layer
open GI.RAM.Quartic.Aligned.Common
open First.Quartic.Inflation.Plan

variable {α : Type} {Γ : Context α} {d cap : α → ℕ} {J : ∀ a, TopBase (d a)}
    (p : ∀ a, Cursor (J a)) (h : Data Γ J) (hc : Num Γ cap)

include h hc

theorem push_word (hb : Given Γ (fun a => (p a).base))
    (hs : Word Γ (fun a => (p a).stack))
    (lt : ∀ a, (p a).base.group < (Slice.full (J a)).group) :
    Word Γ (fun a => ((p a).push (cap a)
      ((p a).base.select (.full (J a)) (lt a))).wire) := by
  let z := fun a => (p a).base.select (.full (J a)) (lt a)
  have hu : Given Γ (fun a => (z a).node.upper) :=
    First.Quartic.Inflation.Plan.select_word h hb (full h.degree h.gens) lt
  have tag := tag_word h hb (fun a => (p a).low) z hu hc
  have line := tag.append ((Fields.frame_word hb).append hu)
  exact (Fields.frame_word hu).append ((Fields.frame_word line).append hs)

theorem advance_word (hw : Word Γ (fun a => (p a).wire)) :
    Word Γ (fun a => (Cursor.advance (cap a) (p a)).wire) := by
  obtain ⟨hb,hs⟩ := Fields.split (w := fun a => slice (p a).base)
    (tail := fun a => (p a).stack) hw
  have low : Given Γ (fun a => (p a).base) := hb
  have test := h.included (full h.degree h.gens) low
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α (fun a => (Slice.full (J a)).group ≤ (p a).base.group)
    apply Word.congr (hw.reindex e)
    intro a
    exact congrArg Cursor.wire ((p a.val).fixed a.property).symm
  · let e := @Subtype.val α (fun a => ¬(Slice.full (J a)).group ≤ (p a).base.group)
    have lt : ∀ z, (p (e z)).base.group < (Slice.full (J (e z))).group :=
      fun z => lt_of_le_not_ge le_top z.property
    apply Word.congr (push_word (fun z => p (e z)) (h.reindex e) (hc.reindex e)
      (low.reindex e) (hs.reindex e) lt)
    intro z
    simp only [e, Function.comp_apply, Cursor.advance, dite_eq_right z.property]

theorem build_word (hr : Image.PermList Γ
    (fun a => (J a).cover.relations.map (J a).cover.group.subtype)) :
    Word Γ (fun a => plan (Inflated.Chain.build (cap a) (.start (J a)) le_rfl)) := by
  let q := fun a i => (Cursor.advance (cap a))^[i] (Cursor.initial (J a))
  let v := fun a i => (q a i).wire
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hd : Data Δ (fun z => J z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have bound : Num Δ (fun z => cap z.1) := hc.pull Prod.fst some (fun _ _ => rfl)
  have first : Word Γ (fun a => v a 0) := by
    apply Word.congr (Fields.frame_word (start (J := J) h.degree hr))
    intro a
    simp only [v, q, Function.iterate_zero_apply, Cursor.initial, Cursor.wire, List.append_nil]
    rfl
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply Word.congr (advance_word (Γ := Δ) (J := fun z => J z.1)
      (fun z => q z.1 z.2) hd bound (Word.input Δ none))
    intro z
    simp only [v, q, Function.iterate_succ_apply']
  have rounds := (Cap.fixed_power h.degree 2).add (Num.const Γ 1)
  apply Word.congr (Word.iterate (v := v) first rounds step (Cursor.budget_num h.degree)
    (fun a => Cursor.wire_space (J a) (cap a)))
  exact fun a => Cursor.result (J a) (cap a)

end GI.RAM.QuarticProjection.Inflation.Plan
