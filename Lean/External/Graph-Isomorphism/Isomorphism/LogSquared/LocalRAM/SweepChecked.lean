module

public import Isomorphism.LogSquared.LocalRAM.SweepTrial

@[expose] public section

/-! # Selecting a test by its computed incidence bits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular

variable {α : Type} {Γ : Formula.Context α} {e : ℕ} (main : GI.CFSG) (x : α → Desk e)
    (tables : TablesPlay Γ (fun i => (x i).port))
    (ok : ∀ i q, Wide.valid q ((x i).port.f q))
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n a : α → ℕ}
    (D : ∀ i, Paired (x i).port.d (m i) (s i) (k i) (n i) (G i) (Q i))
    (data : ∀ i, (D i).Displayed (x i).frame (a i))
    (u v : ∀ i, Perm (n i))
    (h : PairData Γ D) (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
    {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (R : ∀ i, Numbered (x i).port.d (t i) (Y i))
include tables ok h hu hv

theorem checked (dec : ∀ i, Answer (G i) → Answer (Y i))
    (size : ∀ i, Joined.Small (x i).y.F e
      (Trial.call (D i) (data i) (u i) (v i) (R i) (dec i))) :
    let call := fun i => (x i).ask main (D i) (data i) (u i) (v i) (R i) (dec i) (size i)
    Plays Γ (fun i => (x i).port.log (call i))
      (fun i => Solvable.reply (D i).cover ((x i).port.output (call i))) := by
  dsimp only
  apply Plays.cases h.test
  · let f := @Subtype.val α (fun i => (D i).test = true)
    let _ := fun i => (D (f i)).faithful.decidableEq
    have go := diagonal (x := fun i => (x (f i)).port)
      (fun i => (x (f i)).capacity main (D (f i)) (data (f i)))
      (fun i => D (f i)) (fun i => (size (f i)).1) (fun i => (data (f i)).classBound)
      (fun i => (size (f i)).2) (fun i => i.property) (fun i => u (f i)) (fun i => v (f i))
      (h.reindex f) (hu.reindex f) (hv.reindex f)
      (tables.pull f ⟨id,fun _ _ => rfl⟩) (fun i => ok (f i))
    apply go.congr
    · intro i
      rw [Desk.accepted _ _ _ _ _ _ _ _ _ i.property]
      rfl
    intro i
    rw [Desk.accepted _ _ _ _ _ _ _ _ _ i.property]
    rfl
  apply (Plays.done (Word.bit _ false)).congr
  · intro i
    rw [Desk.rejected _ _ _ _ _ _ _ _ _ i.property]
    rfl
  intro i
  rw [Desk.rejected _ _ _ _ _ _ _ _ _ i.property]
  rfl

end GI.LogSquared.Wide.Wire.Sweep
end
