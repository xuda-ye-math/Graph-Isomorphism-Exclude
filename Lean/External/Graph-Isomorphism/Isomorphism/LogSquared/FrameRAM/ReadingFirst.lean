module

public import Isomorphism.LogSquared.FrameRAM.ReadingKeys

@[expose] public section

/-! # Choose the first preimage of each surviving reading -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Affine.Chart.Letters
namespace Readings
variable {X Y : Type} [DecidableEq Y] (f : X → Option Y) (xs : List X)

def sameKey (x y : X) := decide (f y = f x)

def pick (x : X) := ((live f xs).find? (sameKey f x)).getD x
def selected := (keys f xs).map (pick f xs)

theorem found (x : X) (hx : x ∈ keys f xs) :
    (live f xs).find? (sameKey f x) = some (pick f xs x) := by
  unfold pick
  cases e : (live f xs).find? (sameKey f x) with
  | some y => rfl
  | none => exact False.elim (List.find?_eq_none.mp e x
      (inLive f xs x hx) (decide_eq_true rfl))

theorem skip (x : X) (y : Y) (e : f x = some y) :
    xs.find? (sameKey f x) = (live f xs).find? (sameKey f x) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    unfold live at *
    cases a : f u with
    | none =>
      have h : sameKey f x u = false := by simp [sameKey,e,a]
      simp [a,h,ih]
    | some v => simp [a,List.find?_cons,ih]

theorem selected_map {Z : Type} (π : X → Z) (T : Option Y → Z)
    (h : ∀ x ∈ keys f xs, π (pick f xs x) = T (f x)) :
    (selected f xs).map π = (xs.filterMap f).dedup.map (fun y => T (some y)) := by
  rw [selected,List.map_map]
  exact (List.map_congr_left (g := T ∘ f) h).trans (by
    rw [← List.map_map,keys_map,List.map_map]
    rfl)

end Readings

end GI.LogSquared.FrameRAM
end
