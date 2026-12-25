module

public import GIE.Saturation.Update

@[expose] public section

/-! # The whole invariant selection algorithm uses only polynomial time -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces

variable {A : ∀ i, Cut (n i)} {c : ∀ i, Palette (n i)} {x y : ∀ i, Fin (n i)}

theorem series_bound {r} (A : Cut r) (t j : ℕ) : bounded (series A t j) := by
  cases j with
  | zero => exact fun _ _ => Nat.succ_pos _
  | succ j => exact next_bound _ _ _

theorem compute (a : Cut.Known Γ A) (ht : Num Γ t) :
    Look Γ (fun i => stable (A i) (t i)) := by
  let d i := depth (n i)
  have hn := a.order
  have b := hn.mul hn
  have l : Num Γ d := (b.mul b).congr fun _ => by simp [d,depth,Sites]
  let v i j := table (series (A i) (t i) j)
  have z : Look Γ (fun i => series (A i) (t i) 0) :=
    Look.make hn (.const _ 0)
  refine Word.iterateFin (v := v) z l ?_
    (extent_num hn (extent_num hn (width_num hn)))
    (fun _ _ _ => table_bound (series_bound _ _ _))
  let w := fun z : Pos d => v z.1 z.2.val
  let Δ := (Γ.bindFin d).adjoin w
  have r : Look Δ (fun z => series (A z.1) (t z.1) z.2.val) := Word.input Δ none
  have u : Num Δ (fun z => t z.1) := Word.pull (ht.liftFin d).ones id some (fun _ _ => rfl)
  exact update ((a.lift d).adjoin w) r u

theorem diagonal (h : Look Γ c) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => dial (c i) (x i)) := h.get (x := x) (y := x) hx hx

theorem good_test (a : Cut.Known Γ A) (ht : Num Γ t) (h : Look Γ c)
    (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => good (A i) (t i) (c i) (x i)) := by
  apply (a.rest.get (x := x) hx).both
  apply Truth.all a.order (F := fun i y => (A i).rest y → dial (c i) y = dial (c i) (x i) →
    reach (A i) (t i) (c i) (x i) y)
  have f := Num.finIndex Γ n
  have y := diagonal (n := Arrays.next n) (x := Sigma.snd) (h.lift n) f
  exact ((a.rest.lift n).get (x := Sigma.snd) f).imp
    ((Truth.num y ((diagonal (x := x) h hx).liftFin n)).imp
      (((reach_board a h ht).lift n).get (x := fun z => x z.1) (y := Sigma.snd)
        (hx.liftFin n) f))

theorem pick_test (a : Cut.Known Γ A) (ht : Num Γ t) (h : Look Γ c)
    (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => pick (A i) (t i) (c i) (x i)) := by
  apply (good_test (x := x) a ht h hx).both
  apply Truth.all a.order (F := fun i y => good (A i) (t i) (c i) y →
    dial (c i) (x i) ≤ dial (c i) y)
  have f := Num.finIndex Γ n
  have z := good_test (n := Arrays.next n) (x := Sigma.snd) (a.lift n) (ht.liftFin n) (h.lift n) f
  have y := diagonal (n := Arrays.next n) (x := Sigma.snd) (h.lift n) f
  exact z.imp ((Truth.less y ((diagonal (x := x) h hx).liftFin n)).neg.iff fun _ => not_lt)

theorem selected_mask (a : Cut.Known Γ A) (ht : Num Γ t) :
    Mask Γ (fun i => selected (A i) (t i)) := by
  apply Mask.make a.order
  exact pick_test (n := Arrays.next n) (x := Sigma.snd) (a.lift n) (ht.liftFin n)
    ((compute a ht).lift n) (Num.finIndex Γ n)

end GIE.Saturation
