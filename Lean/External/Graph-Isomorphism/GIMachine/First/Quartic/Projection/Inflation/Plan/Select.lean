module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Search

@[expose] public section

/-!
# Iteration of the interval search in the visible action

One pass reads the current upper list and the original lower list.
Exactly the square of the degree many passes suffice, including
idle passes after finding the selected normal section.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Plan

open Formula Image GI.Faithful GI.Faithful.Layer

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)} (p : ∀ a, Above (B a))
    (h : Data Γ J) (hb : Given Γ B) (hu : Given Γ (fun a => (p a).val))

include h hb hu

theorem refine_word : Given Γ (fun a => (refineCut (p a)).val) := by
  have hc := h.cut hb hu
  apply Word.congr (Word.iteEq (h.included hc hb) (Num.const Γ 1) hu
    (Word.iteEq (h.included hu hc) (Num.const Γ 1) hu hc))
  intro a
  by_cases hl : ((B a).cut (p a).val).group ≤ (B a).group
  · simp only [refineCut, dite_eq_left hl, ite_eq_left (bit_true hl)]
  by_cases hh : (p a).val.group ≤ ((B a).cut (p a).val).group
  · simp only [refineCut, dite_eq_right hl, ite_eq_left hh, bit_false hl,
      bit_true hh, zero_ne_one, ↓reduceIte]
  simp only [refineCut, dite_eq_right hl, ite_eq_right hh, bit_false hl,
    bit_false hh, zero_ne_one, ↓reduceIte]

theorem atom_word : Given Γ (fun a => fromAtom (p a)) := by
  let g := fun a => ((B a).pick (p a).val (p a).property).val.val
  have hm := h.grow hb g (pick h.degree hb hu (fun a => (p a).property))
  apply Word.congr (Word.iteEq (h.included hu hm) (Num.const Γ 1)
    (refine_word p h hb hu) hm)
  intro a
  by_cases hh : (p a).val.group ≤ ((B a).grow (g a)).group
  · simp only [fromAtom, ite_eq_left hh, ite_eq_left (bit_true hh), g]
  simp only [fromAtom, ite_eq_right hh, bit_false hh, zero_ne_one, ↓reduceIte, g]

theorem pass_word : Given Γ (fun a => (pass (p a)).val) := by
  have hm := h.derived hb hu
  have ha := atom_word p h hb hu
  apply Word.congr (Word.iteEq (h.included hm hb) (Num.const Γ 1) ha
    (Word.iteEq (h.included hu hm) (Num.const Γ 1) ha hm))
  intro a
  by_cases hl : ((B a).derived (p a).val).group ≤ (B a).group
  · simp only [pass_eq, route, ite_eq_left hl, ite_eq_left (bit_true hl)]
  by_cases hh : (p a).val.group ≤ ((B a).derived (p a).val).group
  · simp only [pass_eq, route, ite_eq_right hl, ite_eq_left hh, bit_false hl,
      bit_true hh, zero_ne_one, ↓reduceIte]
  simp only [pass_eq, route, ite_eq_right hl, ite_eq_right hh, bit_false hl,
    bit_false hh, zero_ne_one, ↓reduceIte]

set_option maxHeartbeats 600000 in
theorem run_word : Given Γ (fun a => selected (p a)) := by
  let q := fun a i => pass^[i] (p a)
  let v := fun a i => (Codec.permutation (J a).degree).list.put
    ((q a i).val.gens.map (J a).cover.group.subtype)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hd : Data Δ (fun z => J z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have hl : Given Δ (fun z => B z.1) := Word.pull hb Prod.fst some (fun _ _ => rfl)
  have old : Given Δ (fun z => (q z.1 z.2).val) := Word.input Δ none
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply Word.congr (pass_word (Γ := Δ) (J := fun z => J z.1) (B := fun z => B z.1)
      (fun z => q z.1 z.2) hd hl old)
    intro z
    simp only [v, q, Function.iterate_succ_apply']
  have hk := (h.degree.mul h.degree).congr (fun a => (pow_two (J a).degree).symm)
  have hs : ∀ a i, i ≤ (J a).degree^2 →
      (v a i).length ≤ Atom.Probe.space (J a).degree ((J a).degree^2) := by
    intro a i _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact (q a i).val.length
  apply Word.congr (Word.iterate (v := v) hu hk step (Atom.Probe.space_num h.degree hk) hs)
  intro a
  simp only [v, q, reaches (p a) _ (p a).val.rank_bound]

omit hu in
theorem select_word (hx : Given Γ U) (lt : ∀ a, (B a).group < (U a).group) :
    Given Γ (fun a => ((B a).select (U a) (lt a)).node.upper) :=
  run_word (fun a => ⟨U a, lt a⟩) h hb hx

end GI.RAM.First.Quartic.Inflation.Plan
