module

public import Isomorphism.LogSquared.ReplayRAM.SpliceSchedule

@[expose] public section

/-! # One parent step and one descent per reached replacement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice


theorem volume (l : List Item) : Stack.weight (l.map child) = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.map_cons,List.length_cons]
    change 1 + Stack.weight (l.map child) = _
    exact (congrArg (1+·) ih).trans (Nat.add_comm ..)

theorem run (l : List Item) (u : Bits) {m : ℕ} (hu : u.length ≤ m)
    (h : ∀ z ∈ l, z.cell.1.length+1 ≤ m ∧ z.cell.2.length ≤ m) :
    Stack.Executes (law l u) m [] u (l.flatMap Item.inner) (1+l.length) := by
  have hl : (l.map child).flatMap Call.log = l.flatMap Item.inner := by
    clear h
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      rfl
  rw [← hl]
  apply Stack.execute _ (Nat.zero_le _) hu
  · rintro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact leaf l u z hz (h z hz).1 (h z hz).2
  · rw [volume]
  · exact .inl ⟨rfl,by rw [Stack.script,List.map_map,List.map_map]; rfl,rfl⟩
end Splice

end GI.LogSquared.Replay
end
