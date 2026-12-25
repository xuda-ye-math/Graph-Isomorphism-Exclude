module

public import Isomorphism.LogSquared.TupleRAM.Fixers

@[expose] public section

/-! # Counting successful rows and selecting the first admissible tuple -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

namespace Available
variable (w : Available Γ q)
include w

theorem measure (S : ∀ i, Subgroup (q i).d.G)
    (h : Num (Γ.bindFin fun i => (q i).d.n)
      (fun z => bit ((q z.1).d.rows.get z.2 ∈ S z.1))) :
    Num Γ (fun i => Nat.card (S i)) := by
  classical
  let p := fun i x => decide (x ∈ (S i : Set (q i).d.G))
  have a : Archive.Visible Γ (fun _ _ => []) (fun i => (q i).d.rows) :=
    Archive.visible w.order (Word.const _ [])
  have b := a.filter p (h.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)
  exact b.count.congr fun i => cardinal (q i).d.table (S i)

theorem passes (h : Archive.Visible Γ (fun i => (q i).code) xs) :
    Num Γ (fun i => bit ((q i).passes (xs i) = true)) := by
  have s := w.measure (fun i => (Star.fixed (q i).σ (xs i)).group) (w.fixed h)
  have u := w.measure (fun i => (last (q i).τ (q i).i (q i).σ (xs i)).group) (w.terminal h)
  have n : Num Γ (fun i => Nat.card (q i).d.G) := w.order.congr fun i => (q i).d.table.length
  have a := Binary.le (Binary.ofNum s) (Binary.ofNum (w.bounds.mul u))
  have b := Binary.le (Binary.ofNum n) (Binary.ofNum (w.leaves.mul u))
  exact (bit_and a b).congr fun i => congrArg bit
    (propext (quotas (q i).A (q i).τ (q i).i (q i).σ (xs i))).symm

theorem chosen : Archive.Visible Γ (fun i => (q i).code) (fun i => (q i).chosen) := by
  let t := fun i => (q i).choices.length
  have r : Archive.Visible (Γ.bindFin t) (fun z => (q z.1).code)
      (fun z => (q z.1).choices.get z.2) := w.trials.entries
  have b := (w.lift t).passes r
  have u := first_value w.trials (fun i => (q i).passes) (fun _ => [])
    (Word.const _ (Replay.receipts [])) b
  exact u

end Available

end GI.LogSquared.Wide.Wire.TuplePlay
end
