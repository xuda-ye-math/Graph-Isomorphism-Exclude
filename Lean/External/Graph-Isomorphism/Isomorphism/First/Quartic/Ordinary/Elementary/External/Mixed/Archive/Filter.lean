module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Visible
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-!
# Conditional selection of complete displayed records
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {α : Type} {Γ : Context α} {X : α → Type u}
    {f : ∀ i, X i → Bits} {l : ∀ i, List (X i)}

theorem singleton_if {v : α → Bits} {P : α → Prop} [∀ i, Decidable (P i)]
    (h : Word Γ v) (b : Num Γ (fun i => bit (P i))) :
    Records Γ id (fun i => if P i then [v i] else []) := by
  apply cases_word b
  · apply (single (x := fun i => v i.val) (f := id) (h.reindex Subtype.val)).congr
    intro i
    exact (ite_eq_left i.property).symm
  apply (none _ id).congr
  intro i
  exact (ite_eq_right i.property).symm

private theorem scan_filter {Y : Type u} (p : Y → Bool) (l : List Y) :
    l.filter p = l.flatMap (fun y => if p y then [y] else []) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.filter_cons,List.flatMap_cons,ih]
    split <;> rfl

theorem Visible.filter (h : Visible Γ f l) (p : ∀ i, X i → Bool)
    (b : Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit (p z.1 ((l z.1).get z.2) = true))) :
    Visible Γ f (fun i => (l i).filter (p i)) := by
  let a := fun i y => if p i y then [f i y] else []
  apply (join l a h.count (singleton_if h.entries b)).congr
  intro i
  simp only [scan_filter,List.map_flatMap]
  apply congrArg (fun g => (l i).flatMap g)
  funext y
  unfold a
  split <;> rfl

theorem Visible.first (h : Visible Γ f l) (p : ∀ i, X i → Bool)
    (b : Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit (p z.1 ((l z.1).get z.2) = true)))
    (i : ∀ z, Fin (l z).length)
    (hit : ∀ z, p z ((l z).get (i z)) = true)
    (miss : ∀ z j, j.val < (i z).val → p z ((l z).get j) ≠ true) :
    Word Γ (fun z => f z ((l z).get (i z))) :=
  h.get i (firstFin (p := fun z j => p z ((l z).get j) = true) h.count b i hit miss)
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

