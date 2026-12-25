module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Visible

@[expose] public section

/-!
# Lists of displayed images and concatenations
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

universe v w

variable {α : Type} {Γ : Context α}
    {X : α → Type u} {Y : α → Type v} {Z : α → Type w}
    {f : ∀ i, Y i → Bits} (l : ∀ i, List (X i))

theorem map (p : ∀ i, X i → Y i) (n : Num Γ (fun i => (l i).length))
    (h : Word (Γ.bindFin (fun i => (l i).length))
      (fun z => f z.1 (p z.1 ((l z.1).get z.2)))) :
    Visible Γ f (fun i => (l i).map (p i)) := by
  have m := visible (f := fun i => f i ∘ p i) (l := l) n h
  exact Records.congr m fun _ => List.map_map.symm

theorem flatMap (p : ∀ i, X i → List (Y i)) (n : Num Γ (fun i => (l i).length))
    (h : Visible (Γ.bindFin (fun i => (l i).length)) (fun z => f z.1)
      (fun z => p z.1 ((l z.1).get z.2))) :
    Visible Γ f (fun i => (l i).flatMap (p i)) := by
  have m := join (f := id) l (fun i x => (p i x).map (f i)) n h
  exact Records.congr m fun _ => List.map_flatMap.symm

theorem product (s : ∀ i, List (Z i)) (p : ∀ i, X i × Z i → Y i)
    (n : Num Γ (fun i => (l i).length)) (m : Num Γ (fun i => (s i).length))
    (h : Word ((Γ.bindFin (fun i => (l i).length)).bindFin fun z => (s z.1).length)
      (fun z => f z.1.1 (p z.1.1 ((l z.1.1).get z.1.2,(s z.1.1).get z.2)))) :
    Visible Γ f (fun i => ((l i) ×ˢ (s i)).map (p i)) := by
  let t := fun i x => (s i).map (fun y => p i (x,y))
  apply Visible.congr (l := fun i => (l i).flatMap (t i))
  · apply flatMap l t n
    exact map (Γ := Γ.bindFin fun i => (l i).length) (f := fun z => f z.1)
      (fun z => s z.1) (fun z y => p z.1 ((l z.1).get z.2,y))
      (m.liftFin _) h
  · intro i
    induction l i with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.product_cons, List.map_append, ih, List.map_map]
      rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

