module

public import Isomorphism.LogSquared.ReplayRAM.SpliceTag

@[expose] public section

/-! # Place a child trace at every occurrence in the parent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice


structure Item where
  cell : Bits × Bits
  inner : Script

def child (z : Item) : Call := ⟨true,true :: z.cell.1,z.cell.2,z.inner,1⟩
def direct (z : Bits × Bits) : Call := ⟨false,z.1,z.2,[z],0⟩

def law (l : List Item) (u : Bits) : Stack.Rule := fun x r y =>
  (x = [] ∧ r = (l.map Item.cell).map (tag [true,true]) ∧ y = u) ∨
  ∃ z ∈ l, x = true :: z.cell.1 ∧ r = z.inner.map (tag [false]) ∧ y = z.cell.2

theorem leaf (l : List Item) (u : Bits) {m : ℕ} (z : Item) (h : z ∈ l)
    (q : z.cell.1.length+1 ≤ m) (a : z.cell.2.length ≤ m) :
    Stack.Ready (law l u) m (child z) := by
  refine ⟨fun _ => ?_,fun no => by cases no⟩
  have point : Stack.Executes (law l u) m (true :: z.cell.1) z.cell.2
      ((z.inner.map direct).flatMap Call.log) 1 := by
    apply Stack.execute _ q a
    · rintro w hw
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      exact ⟨(fun no => by cases no),fun _ => ⟨rfl,rfl⟩⟩
    · have hz : ∀ t : Script, Stack.weight (t.map direct) = 0 := by
        intro t
        induction (t : Script) with
        | nil => rfl
        | cons _ _ ih =>
          change 0 + Stack.weight _ = _
          rw [ih,Nat.zero_add]
      rw [hz]
    · exact .inr ⟨z,h,rfl,by rw [Stack.script,List.map_map];rfl,rfl⟩
  have hl : (z.inner.map direct).flatMap Call.log = z.inner := by
    generalize z.inner = r
    induction r with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.flatMap_cons,ih]; rfl
  rw [hl] at point
  exact point

end Splice

end GI.LogSquared.Replay
end
