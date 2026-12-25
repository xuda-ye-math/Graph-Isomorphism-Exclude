module

public import Isomorphism.LogSquared.LocalRAM.SweepProbe

@[expose] public section

/-! # Enumerating all labels for one marked cell -/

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
    (tables : TablesPlay Γ x) (h : Focus.Data Γ t) (hl : Num Γ l)

variable (u v : ∀ i, Fin (k i)) (hv : Num Γ (fun i => (v i).val))
    (visible : Focus.Probe Γ (fun i => (D i).mark.expanded)
      (fun i => (D i).mark.index (u i)) (fun i => (D i).probe (u i)))

include tables hl hv visible

theorem branches :
    Plays Γ (fun i => (x i).log (Focused.Marked.branches (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee))
      (fun i => Focus.vector (t i).coverNumbered
        ((x i).output (Focused.Marked.branches (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee))) := by
  apply fill (Q := fun i => Limited (x i).F (x i).c (x i).w (x i).u)
    (A := fun _ q => Wide.reply q) hl
    (fun i => (t i).coverNumbered) (fun i => Focused.Marked.branch (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee)
    (fun i => (x i).f) (fun i => (x i).script)
  intro β Δ e addr he z hz
  exact send (x := fun b => x (e b)) (D := fun b => (D (e b)).probe (u (e b)))
    (fun b => H (e b)) (fun b => (D (e b)).mark.width (hw (e b)) (pad (e b)))
    (tables.pull e ⟨addr,he⟩)
    (visible.pull e addr he) (fun b => finProdFinEquiv (v (e b),z b))
    (indexPair (fun b => v (e b)) z (hl.pull e addr he) (hv.pull e addr he) hz)

include h in
theorem cell :
    Plays Γ (fun i => (x i).log (Focused.Marked.cell (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output (Focused.Marked.cell (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee))) := by
  let z := fun i => (x i).output (Focused.Marked.branches (x i).tables (H i).space (H i).packets (D i)
        (hw i) (pad i) (u i) (v i) (H i).fee)
  have run := branches H hw pad tables hl u v hv visible
  have finish := run.finish (v := fun i => QuarticJoined.reply (t i).coverNumbered
      (Linked.Input.Mark.combine (t i) (z i)))
    (fun e hw => (h.reindex e).combine (fun b => z (e b)) hw)
  apply finish.congr
  · intro i
    simp only [Port.log,events,Focused.Marked.cell,Query.requests,Query.requests_bind,
      List.append_nil]
  intro i
  simp only [Port.output,Focused.Marked.cell,Query.run,Query.run_bind]
  rfl

end GI.LogSquared.Wide.Wire.Sweep
end
