module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrder

@[expose] public section

/-! # Emit a row address exactly when its filter succeeds -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PositionTape

theorem emit {X Y : Type} (l : List X) (f : X → Option Y) (w : Y → Bits) :
    (l.filterMap f).map w = l.flatMap fun i => ((f i).map w).toList := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : f i <;> simp [e,ih]

theorem selected {X : α → Type} {n : α → ℕ}
    (f : ∀ i, Fin (n i) → Option (X i)) (w : ∀ i, X i → Bits)
    (v : ∀ i, Fin (n i) → Bits)
    (hn : Num Γ n) (hv : Word (Γ.bindFin n) (fun z => v z.1 z.2))
    (hs : Num (Γ.bindFin n) (fun z => bit ((f z.1 z.2).isSome = true)))
    (eq : ∀ i j x, f i j = some x → w i x = v i j) :
    Archive.Visible Γ w (fun i => (List.finRange (n i)).filterMap (f i)) := by
  let l := fun i j => if (f i j).isSome = true then [v i j] else []
  apply (Archive.combine l (Archive.singleton_if hv hs) hn).congr
  intro i
  rw [Archive.full,emit]
  apply congrArg (fun k => (List.finRange (n i)).flatMap k)
  funext j
  unfold l
  cases h : f i j with
  | none => rfl
  | some x => simp [eq i j x h]

theorem selectedList {X Y : α → Type} (l : ∀ i, List (Y i)) (f : ∀ i, Y i → Option (X i))
    (w : ∀ i, X i → Bits) (v : ∀ i, Fin (l i).length → Bits)
    (hn : Num Γ (fun i => (l i).length))
    (hv : Word (Γ.bindFin fun i => (l i).length) (fun z => v z.1 z.2))
    (hs : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit ((f z.1 ((l z.1).get z.2)).isSome = true)))
    (eq : ∀ i j x, f i ((l i).get j) = some x → w i x = v i j) :
    Archive.Visible Γ w (fun i => (l i).filterMap (f i)) := by
  apply (selected (fun i j => f i ((l i).get j)) w v hn hv hs eq).congr
  intro i
  exact (List.filterMap_map (l := List.finRange (l i).length)
    (f := (l i).get) (g := f i)).symm.trans (by rw [List.map_get_finRange])

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
