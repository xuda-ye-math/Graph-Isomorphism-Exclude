module

public import Isomorphism.Enumeration.Chief.Rows.Masks
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Digits

@[expose] public section

/-!
# Positions of active and spectral axes

The four indices of each active slot occur consecutively, followed by
the spectral axes in their native list order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.Axes

open Formula Image GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α} {X Y : α → Type} {xs : ∀ i, List (X i)} {ys : ∀ i, List (Y i)}

theorem branch {P : α → Prop} {f : α → ℕ} (hp : Num Γ (fun i => bit (P i)))
    (yes : Num (Γ.reindex (@Subtype.val α P)) (fun z => f z.val))
    (no : Num (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun z => f z.val)) :
    Num Γ f := cases_word hp yes no

theorem less {a b : α → ℕ} (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun i => bit (a i < b i)) := by
  apply (ha.iteLt hb (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem four : Num Γ (fun _ => (List.finRange 4).length) :=
  (Num.const _ 4).congr fun _ => List.length_finRange.symm

theorem active {a : ∀ i, X i} {k : α → Fin 4} (ha : Spectral.At Γ xs a)
    (hk : Num Γ (fun i => (k i).val)) :
    Spectral.At Γ (fun i => Digit.axes (xs i) (ys i)) (fun i => Sum.inl (a i,k i)) := by
  obtain ⟨j,hj,e⟩ := ha.pair (Spectral.At.ofFin (r := k) hk) four
  refine ⟨fun i => ⟨(j i).val,by
    simp only [Digit.axes,List.length_append,List.length_map]
    exact lt_of_lt_of_le (j i).isLt (Nat.le_add_right _ _)⟩,hj,?_⟩
  intro i
  have h := e i
  rw [List.get_eq_getElem] at h
  simp only [List.get_eq_getElem,Digit.axes,List.getElem_append_left
    (show (j i).val < ((xs i ×ˢ List.finRange 4).map (Sum.inl (β := Y i))).length by
      rw [List.length_map]; exact (j i).isLt),List.getElem_map,h]

theorem spectral {b : ∀ i, Y i} (hx : Num Γ (fun i => (xs i).length))
    (hb : Spectral.At Γ ys b) :
    Spectral.At Γ (fun i => Digit.axes (xs i) (ys i)) (fun i => Sum.inr (b i)) := by
  obtain ⟨j,hj,e⟩ := hb
  let l := fun i => (xs i ×ˢ List.finRange 4).map (Sum.inl (β := Y i))
  have hl : Num Γ (fun i => (l i).length) := (hx.mul four).congr fun i => by
    rw [List.length_map,List.length_product]
  refine ⟨fun i => ⟨(l i).length + (j i).val,by
    change _ < (l i ++ (ys i).map Sum.inr).length
    rw [List.length_append,List.length_map (f := Sum.inr (α := X i × Fin 4))]
    exact Nat.add_lt_add_left (j i).isLt _⟩,hl.add hj,?_⟩
  intro i
  have h := e i
  rw [List.get_eq_getElem] at h
  change (l i ++ (ys i).map Sum.inr)[(l i).length + (j i).val] = _
  rw [List.getElem_append_right (Nat.le_add_right _ _),List.getElem_map]
  simpa only [Nat.add_sub_cancel_left] using congrArg (Sum.inr (α := X i × Fin 4)) h

theorem length (hx : Num Γ (fun i => (xs i).length)) (hy : Num Γ (fun i => (ys i).length)) :
    Num Γ (fun i => (Digit.axes (xs i) (ys i)).length) :=
  ((hx.mul four).add hy).congr fun i => by
    rw [Digit.axes,List.length_append,List.length_map,List.length_map,List.length_product]

theorem entry (f : ∀ i, X i × Fin 4 ⊕ Y i → ℕ)
    (hx : Num Γ (fun i => (xs i).length))
    (left : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ z : ∀ t, X (e t) × Fin 4, Spectral.At Δ (fun t => xs (e t)) (fun t => (z t).1) →
        Num Δ (fun t => f (e t) (.inl (z t))))
    (right : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ z : ∀ t, Fin (ys (e t)).length, Num Δ (fun t => (z t).val) →
        Num Δ (fun t => f (e t) (.inr ((ys (e t)).get (z t)))))
    (j : ∀ i, Fin (Digit.axes (xs i) (ys i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => f i ((Digit.axes (xs i) (ys i)).get (j i))) := by
  let l := fun i => (xs i ×ˢ List.finRange 4).map (Sum.inl (β := Y i))
  have hl : Num Γ (fun i => (l i).length) := (hx.mul four).congr fun i => by
    rw [List.length_map,List.length_product]
  let P := fun i => (j i).val < (l i).length
  apply branch (P := P) (less hj hl)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let k := fun t : Subtype P => (⟨(j (e t)).val,by
      have u := t.property
      unfold P l at u
      rw [List.length_map] at u
      exact u⟩ : Fin (xs (e t) ×ˢ List.finRange 4).length)
    let z := fun t => (xs (e t) ×ˢ List.finRange 4).get (k t)
    have hz : Spectral.At (Γ.reindex e) (fun t => xs (e t) ×ˢ List.finRange 4) z :=
      ⟨k,hj.reindex e,fun _ => rfl⟩
    apply (left e inc z (hz.parts four).1).congr
    intro t
    have tlt : (j (e t)).val < (l (e t) ++ (ys (e t)).map Sum.inr).length := (j (e t)).isLt
    change _ = f (e t) ((l (e t) ++ (ys (e t)).map Sum.inr)[(j (e t)).val]'tlt)
    rw [List.getElem_append_left (show (j (e t)).val < (l (e t)).length from t.property)]
    simp only [l,List.getElem_map,z,k,List.get_eq_getElem]
  · let e := @Subtype.val α (fun i => ¬ P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let k := fun t : {i // ¬ P i} => (⟨(j (e t)).val - (l (e t)).length,by
      have u := (j (e t)).isLt
      change _ < (l (e t) ++ (ys (e t)).map Sum.inr).length at u
      rw [List.length_append,List.length_map (f := Sum.inr (α := X (e t) × Fin 4))] at u
      have v : ¬ (j (e t)).val < (l (e t)).length := t.property
      omega⟩ : Fin (ys (e t)).length)
    apply (right e inc k ((hj.sub hl).reindex e)).congr
    intro t
    have tlt : (j (e t)).val < (l (e t) ++ (ys (e t)).map Sum.inr).length := (j (e t)).isLt
    change _ = f (e t) ((l (e t) ++ (ys (e t)).map Sum.inr)[(j (e t)).val]'tlt)
    rw [List.getElem_append_right (show (l (e t)).length ≤ (j (e t)).val from le_of_not_gt t.property)]
    simp only [k,List.get_eq_getElem,List.getElem_map]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.Axes

end
