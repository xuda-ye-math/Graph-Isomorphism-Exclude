module

public import Isomorphism.LogSquared.VectorRAM.Threshold
public import Isomorphism.LogSquared.TerminalRAM.Merge

@[expose] public section

/-! # Replay of the solvable exit and transfer of the unsolved case -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

variable {H : Test e}

set_option exponentiation.threshold 4096 in
theorem shows (large : Down H) : Shows (threshold H) := by
  intro α Γ x h v l y ok hw hl
  let t : α → WideEnd.Scene e := fun i => ⟨x i,v i⟩
  have g : WideEnd.Input Γ t := given h v hw hl
  have size : Num Γ (fun i => (t i).size) := sizeWord h
  have limit := Cap.fixed_power size 12
  let P := fun i => (t i).reps ≠ []
  apply Plays.cases (g.small limit)
  · let f := @Subtype.val α P
    have p : ∀ i, (t (f i)).reps ≠ [] := fun i => i.property
    have d := (g.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)).solve
      (fun i => (v (f i)).ordered) (limit.reindex f) p
    exact (Plays.done d).congr (fun i => ((ok (f i)).1 (p i)).1.symm)
      (fun i => ((ok (f i)).1 (p i)).2.symm)
  · let f := @Subtype.val α (fun i => ¬P i)
    have p : ∀ i, (t (f i)).reps = [] := fun i => Classical.byContradiction i.property
    exact large (fun i => t (f i)) (h.reindex f) (g.pull f id (fun _ _ => rfl))
      (size.reindex f) p _ _ (fun i => (ok (f i)).2 (p i))

end GI.LogSquared.Wide.Wire.Payload.Motion
end
