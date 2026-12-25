module

public import Isomorphism.LogSquared.FrameRAM.GradeCompare
public import Isomorphism.LogSquared.CosetRAM.Reps

@[expose] public section

/-! # Recover the prescribed order of defined readings -/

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

def live := xs.filter (fun x => (f x).isSome)
def keys := Last.keep f (live f xs)

omit [DecidableEq Y] in
theorem live_iff (x : X) : x ∈ live f xs ↔ x ∈ xs ∧ (f x).isSome :=
  List.mem_filter

omit [DecidableEq Y] in
theorem live_map : (live f xs).map f = (xs.filterMap f).map some := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold live at *
    cases h : f x <;> simp [h,ih]

theorem keys_map : (keys f xs).map f = (xs.filterMap f).dedup.map some := by
  rw [keys,Last.map,live_map]
  exact List.dedup_map_of_injective (show Function.Injective (@some Y) from fun _ _ => Option.some.inj) _

theorem defined (x : X) (hx : x ∈ keys f xs) : ∃ y, f x = some y := by
  have h := List.mem_map_of_mem (f := f) hx
  rw [keys_map] at h
  obtain ⟨y,_,hy⟩ := List.mem_map.mp h
  exact ⟨y,hy.symm⟩

theorem inLive (x : X) (hx : x ∈ keys f xs) : x ∈ live f xs := by
  unfold keys Last.keep at hx
  obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  unfold Last.row at hx
  split at hx
  · rw [List.mem_singleton.mp hx]
    exact List.get_mem _ _
  · simp at hx

end Readings

end GI.LogSquared.FrameRAM
end
