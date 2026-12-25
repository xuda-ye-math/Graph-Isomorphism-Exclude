module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Search

@[expose] public section

/-!
# The first classified section

The affine series uses `Slice.search`. The interval test stops as
soon as a section is classified. A stable-action cut after acceptance
would change the slice sequence of the original dialogue.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Search

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful GI.Faithful.Layer
open GI.RAM.First.Quartic.Inflation.Plan (Above Data Given pick)

section

variable {d : ℕ} {J : TopBase d} {B : Slice J} (p : Above B)

def advance : Above B :=
  match B.decide p.val p.property with
  | .accept _ => p
  | .split M h _ => ⟨M,h⟩

def found := (B.search p.val p.property).upper

theorem converge (n : ℕ) (hn : p.val.rank ≤ n) :
    (advance^[n] p).val = found p := by
  induction n generalizing p with
  | zero =>
    have := B.rank_mono p.val p.property
    omega
  | succ n ih =>
    rw [found,Slice.search]
    cases he : B.decide p.val p.property with
    | accept =>
      have eq : advance p = p := by rw [advance,he]
      rw [Function.iterate_fixed eq]
    | split M lo hi =>
      rw [Function.iterate_succ_apply,advance,he]
      have := M.rank_mono p.val hi
      exact ih ⟨M,lo⟩ (by dsimp; omega)

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ i, TopBase (d i)}
    {B : ∀ i, Slice (J i)} (p : ∀ i, Above (B i))
    (h : Data Γ J) (hb : Given Γ B) (hu : Given Γ (fun i => (p i).val))

include h hb hu

theorem tick : Given Γ (fun i => (advance (p i)).val) := by
  let g := fun i => ((B i).pick (p i).val (p i).property).val.val
  have hg := h.grow hb g (pick h.degree hb hu (fun i => (p i).property))
  have hm := h.derived hb hu
  have atom := Word.iteEq (h.included hu hg) (Num.const Γ 1) hu hg
  apply Word.congr (Word.iteEq (h.included hm hb) (Num.const Γ 1) atom
    (Word.iteEq (h.included hu hm) (Num.const Γ 1) atom hm))
  intro i
  by_cases hl : ((B i).derived (p i).val).group ≤ (B i).group
  · by_cases he : (p i).val.group ≤ ((B i).grow (g i)).group <;>
      simp only [g] at he <;>
      simp only [advance,Slice.decide,dite_eq_left hl,Slice.useAtom,bit_true hl,
        he,g,bit_eq,↓reduceDIte,↓reduceIte]
  by_cases hh : (p i).val.group ≤ ((B i).derived (p i).val).group
  · by_cases he : (p i).val.group ≤ ((B i).grow (g i)).group <;>
      simp only [g] at he <;>
      simp only [advance,Slice.decide,dite_eq_right hl,dite_eq_left hh,Slice.useAtom,
        bit_false hl,bit_true hh,zero_ne_one,he,g,bit_eq,↓reduceDIte,↓reduceIte]
  simp only [advance,Slice.decide,dite_eq_right hl,dite_eq_right hh,
    bit_false hl,bit_false hh,zero_ne_one,↓reduceIte]

theorem run : Given Γ (fun i => found (p i)) := by
  let v := fun i n => (Codec.permutation (J i).degree).list.put
    ((advance^[n] (p i)).val.gens.map (J i).cover.group.subtype)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have old : Given Δ (fun z => (advance^[z.2] (p z.1)).val) := Word.input Δ none
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply Word.congr (tick (Γ := Δ) (J := fun z => J z.1) (B := fun z => B z.1)
      (fun z => advance^[z.2] (p z.1)) (h.pull Prod.fst some (fun _ _ => rfl))
      (Word.pull hb Prod.fst some (fun _ _ => rfl)) old)
    intro z
    simp only [v,Function.iterate_succ_apply']
  have hn := (h.degree.mul h.degree).congr fun a => (pow_two (J a).degree).symm
  have hs (i n) (_ : n ≤ (J i).degree^2) :
      (v i n).length ≤ Atom.Probe.space (J i).degree ((J i).degree^2) := by
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact (advance^[n] (p i)).val.length
  apply Word.congr (Word.iterate (v := v) hu hn step (Atom.Probe.space_num h.degree hn) hs)
  intro i
  simp only [v,converge (p i) _ (p i).val.rank_bound]

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Search
