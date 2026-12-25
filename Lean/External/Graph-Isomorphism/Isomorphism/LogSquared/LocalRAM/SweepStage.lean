module

public import Isomorphism.LogSquared.LocalRAM.SweepCell
public import Isomorphism.LogSquared.LocalRAM.SweepRestore

@[expose] public section

/-! # The marked stage as an ordered grid followed by a single restoration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

variable {α : Type} {Γ : Formula.Context α} {x : α → Port}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    (H : ∀ i, Room (x i) (a i) (B i)) (hw : ∀ i, (t i).width ≤ (H i).W)

variable {D : ∀ i, (t i).Marked (l i) (a i) (B i)}
    [∀ i, DecidableEq (G i)]
    (pad : ∀ i, k i * (l i + 1) ≤ (H i).W)
    (tables : TablesPlay Γ x)
    (h : Regular.RowFocus.MarkedData Γ t D)

include tables h

theorem stage :
    Plays Γ (fun i => (x i).log (Focused.Marked.solve (x i).tables
      (H i).space (H i).packets (D i) (hw i) (pad i) (H i).fee))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output (Focused.Marked.solve (x i).tables
          (H i).space (H i).packets (D i) (hw i) (pad i) (H i).fee))) := by
  let call := fun i u v => Focused.Marked.cell (x i).tables (H i).space (H i).packets
    (D i) (hw i) (pad i) u v (H i).fee
  have played := grid (x := x) h.data.rowCount (fun i => (t i).coverNumbered) call (by
    intro β Δ e r he u v hu hv
    exact cell (x := fun b => x (e b)) (D := fun b => D (e b))
      (fun b => H (e b)) (fun b => hw (e b)) (fun b => pad (e b))
      (tables.pull e ⟨r,he⟩) (h.data.pull e r he) (h.count.pull e r he)
      u v hv (h.probe e ⟨r,he⟩ u hu))
  let p := fun i => Gather.grid (call i)
  let M := fun i => (x i).output (p i)
  let q := fun i m => Recover.send (x i).tables (H i).space (H i).packets
    (D i).fit (hw i) m (H i).fee
  have run := played.bind (r := fun i => (x i).log (q i (M i)))
    (v := fun i => QuarticJoined.reply (t i).coverNumbered ((x i).output (q i (M i))))
    (fun e hv => recover (x := fun b => x (e b)) (M := fun b => M (e b))
      (fun b => H (e b)) (fun b => hw (e b)) (fun b => (D (e b)).fit)
      (tables.pull e ⟨id,fun _ _ => rfl⟩) (h.data.reindex e)
      (h.split.pull e id (fun _ _ => rfl)) hv)
  apply run.congr
  · intro i
    exact ((x i).log_bind (p i) (q i)).symm
  intro i
  rw [Port.output,Port.output,Focused.Marked.solve,Gather.solve,Query.run_bind]

end GI.LogSquared.Wide.Wire.Sweep
end
