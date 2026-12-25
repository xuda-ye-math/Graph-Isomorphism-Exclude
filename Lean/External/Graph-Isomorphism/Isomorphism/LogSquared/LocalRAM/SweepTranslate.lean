module

public import Isomorphism.LogSquared.LocalRAM.SweepChecked

@[expose] public section

/-! # Reconstructing the target column and shrinking the translated answer -/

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

variable (π : ∀ i, G i →* Y i) (z : ∀ i, Y i)
    (ht : Num Γ t) (hz : Scan.Table Γ (fun i => (R i).action (z i)))
    (hπ : PermList Γ (fun i => (D i).generators.map ((R i).action.comp (π i))))
include ht hz hπ

theorem translated (size : ∀ i, Joined.Small (x i).y.F e
    (Trial.call (D i) (data i) (u i) (v i) (R i)
      (fun w => w.map (translateAlong (π i) (z i))))) :
    let trial := fun i => Trial.call (D i) (data i) (u i) (v i) (R i)
      (fun w => w.map (translateAlong (π i) (z i)))
    Plays Γ (fun i => (x i).port.log ((x i).solve main (trial i) (size i)))
      (fun i => QuarticJoined.reply (R i) ((x i).port.output ((x i).solve main (trial i) (size i)))) := by
  let w := fun i => (x i).port.output ((x i).ask main (D i) (data i) (u i) (v i)
    (R i) (fun w => w.map (translateAlong (π i) (z i))) (size i))
  have col : Column Γ (fun i => (x i).numbering (D i) (data i))
      (fun i => (R i).action.comp (π i)) := ⟨h.degree,ht,h.cover,hπ⟩
  have run := checked main x tables ok D data u v h hu hv R
    (fun i w => w.map (translateAlong (π i) (z i))) size
  have result := run.finish (v := fun i => QuarticJoined.reply (R i)
      (Tables.shrink (R i) ((w i).map (translateAlong (π i) (z i))))) (by
    intro β e hw
    have hc := (col.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).change
      (fun b => w (e b)) hw
    have shift := Solvable.shift (fun b => (R (e b)).action) (fun b => π (e b))
      (fun b => z (e b)) (fun b => w (e b)) (ht.reindex e) (hz.reindex e) hc
    exact Rows.Paired.shorten (fun b => R (e b))
      (fun b => (w (e b)).map (translateAlong (π (e b)) (z (e b)))) (ht.reindex e) shift)
  dsimp only
  apply result.congr
  · intro i
    erw [Desk.decode (x i) main (D i) (data i) (u i) (v i) (R i)
      (fun w => w.map (translateAlong (π i) (z i))) (size i) rfl,Port.log_bind]
    exact (List.append_nil _).symm
  intro i
  erw [Desk.decode (x i) main (D i) (data i) (u i) (v i) (R i)
      (fun w => w.map (translateAlong (π i) (z i))) (size i) rfl,Port.output,Query.run_bind]
  rfl

end GI.LogSquared.Wide.Wire.Sweep
end
