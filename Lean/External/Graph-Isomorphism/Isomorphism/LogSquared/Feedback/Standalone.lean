module

public import Isomorphism.LogSquared.Feedback.Tape
public import GIMachine.Window.Registered

@[expose] public section

/-!
# Charging the two external words

A block operates in register zero. A standalone RAM run starts in
the prescribed initial state and returns in register one. Both the
move and the output length are charged to the same external budget.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

universe u
variable {ι : Type u} {N d : ι → ℕ} {x y : ι → Bits} {k : ℕ}

theorem standalone (block : Implements k N d x y) (size : ∀ i, (x i).length ≤ N i) :
    ∃ (p : Program) (a b : ℕ), ∀ i,
      RunsIn p (x i) (y i) (LogSquaredBudget a b (N i) (d i)) := by
  obtain ⟨P,t,u,h⟩ := block
  have raw : Paid N d (fun i => (x i).length) := (Paid.input _ _).mono size
  have time : Paid N d (fun i => LogSquaredBudget t u (N i) (d i)) := ⟨t,u,fun _ => le_rfl⟩
  have out : Paid N d (fun i => (y i).length) :=
    (raw.add time).mono (fun i => (h i).length)
  let c := Paid.const N d
  have move := ((c 10).mul out).add (c 3)
  obtain ⟨a,b,price⟩ := (raw.add (((c 1).add time).add move)).add out
  refine ⟨P.seq Window.moveResult,a,b,fun i => ?_⟩
  have run := h i (State.initial (x i)) (by
    intro j hj
    simp only [State.initial,ite_eq_right (show j ≠ 0 by omega)]) ⟨rfl,rfl,rfl⟩
  rw [State.set_eq _ (show (State.initial (x i)).reg 0 = x i from rfl)] at run
  exact (run.seq (Window.move_result _ _)).application (State.set_here ..) (price i)

end GI.LogSquared.Feedback
end
