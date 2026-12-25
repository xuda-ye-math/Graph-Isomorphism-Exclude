module

public import Isomorphism.LogSquared.FrameRAM.ScheduleRows

@[expose] public section

/-! # Recover the saved keys and their lifts without changing the order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks
namespace Schedule


variable {F H : α → Type} [∀ i, Field (F i)] [∀ i, Group (H i)]
    {k n : α → ℕ} (D : ∀ i, Centers (F i) (H i) (Fin (k i)))
    [∀ i j l, DecidableEq (Iso (D i) j l)] (s : ∀ i, List (H i))
    (P : ∀ i, Shape (Fin (k i))) (v : ∀ i, H i → Perm (n i))

open Replay
variable (hk : Num Γ k) (h : Lines D s P v Γ)
include hk h in

theorem keys :
    Archive.Visible Γ (fun i q => code (k := k i) (v i) q.val)
      (fun i => (calls (D i) (s i) (P i) (List.finRange (k i))).attach) := by
  refine Archive.Records.congr (rows D s P v hk h) ?_
  intro i
  exact List.attach_map_val.symm

variable {v} {t : ∀ i, Request (Fin (k i)) (H i)}

omit [∀ i, Group (H i)] in
theorem parts (w : Word Γ (fun i => code (v i) (t i))) :
    Num Γ (fun i => (t i).1.val) ∧ Num Γ (fun i => (t i).2.1.val) ∧
      Scan.Table Γ (fun i => v i (t i).2.2) := by
  refine ⟨w.headField.congr fun _ => field_zero _ _,?_,?_⟩
  · exact (payload w).headField.congr fun _ => by simp only [code,body_tag,field_zero]
  exact (payload (payload w)).congr fun _ => by simp only [code,body_tag]

end Schedule

end GI.LogSquared.FrameRAM
end
