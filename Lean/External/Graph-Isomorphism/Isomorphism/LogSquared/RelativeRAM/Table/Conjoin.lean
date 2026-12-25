module

public import Isomorphism.LogSquared.RelativeRAM.Table.Stream

@[expose] public section

/-! # From the individual orbit dialogues to a complete table answer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}

variable {n : α → ℕ} (call : ∀ i, Fin (n i) → (x i).X.Program (x i).Value)

theorem conjoin (env : Arena Γ x) (data : Coordinates Γ x)
    (phy : Physical Γ (fun i => (x i).X)) (hn : Num Γ n)
    (cells : Batch.Cells Γ (fun i j => (x i).X.log (call i j))
      (fun i j => (x i).result (call i j))) :
    Plays Γ (fun i => (x i).X.log (VisibleTable.conjoin (x i).D (x i).h (x i).fee (x i).hi (call i)))
      (fun i => (x i).result (VisibleTable.conjoin (x i).D (x i).h (x i).fee (x i).hi (call i))) := by
  let first := fun i => Collect.fill none (call i) (List.finRange (n i))
  let v := fun i => (x i).X.output (first i)
  have run : Plays Γ (fun i => (x i).X.log (first i))
      (fun i => Focus.vector (x i).D.base (v i)) :=
    Sweep.fill (Q := fun i => Limited (x i).X.F (x i).X.c (x i).X.w (x i).X.u)
      (A := fun _ z => z.val.val.Reply) hn (fun i => (x i).D.base) call
      (fun i => (x i).X.f) (fun i => (x i).X.script) cells
  let last := fun i => (x i).conjunction (List.ofFn (v i))
  have both := Plays.bind (r := fun i => (x i).X.log (last i))
    (v := fun i => (x i).result (last i)) run (by
      intro β f hw
      have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
      exact after_rows (fun i => v (f i)) (env.pull inc) (data.pull inc) (phy.pull inc)
        (hn.reindex f) hw)
  apply both.congr
  · exact fun i => ((x i).X.log_bind (first i) (fun a => (x i).conjunction (List.ofFn a))).symm
  intro i
  rw [Fiber.result,VisibleTable.conjoin,Sweep.Port.output,Fiber.result,Sweep.Port.output,
    Query.run_bind]

end GI.LogSquared.Wide.Wire.RelativeRun
end
