module

public import Isomorphism.LogSquared.FrameRAM.GradeRepresentatives

@[expose] public section

/-! # Encode both factor positions and the actual lift of a center arrow -/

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


def code {H : Type} {k n : ℕ} (v : H → Perm n) (q : Request (Fin k) H) :=
  Codec.nat.put q.1.val ++ (Codec.nat.put q.2.1.val ++ (Codec.permutation n).put (v q.2.2))

variable {H : α → Type} {k n : α → ℕ} (v : ∀ i, H i → Perm (n i))
    (r t : ∀ i, Fin (k i)) (hr : Num Γ (fun i => (r i).val))
    (ht : Num Γ (fun i => (t i).val)) (hn : Num Γ n)
    (xs : ∀ i, List (H i)) (w : PermList Γ (fun i => (xs i).map (v i)))
include hr ht hn w

theorem line :
    Archive.Visible Γ (fun i => code (k := k i) (v i))
      (fun i => (xs i).map (fun g => (r i,t i,g))) := by
  apply Archive.map xs (fun i g => (r i,t i,g)) (Atom.Probe.count (l := xs) (f := v) w)
  let m := fun i => (xs i).length
  exact (hr.put.liftFin m).append ((ht.put.liftFin m).append
    (Atom.Probe.entries (l := xs) (f := v) w hn))

theorem lineIf (use : α → Bool) (h : Num Γ (fun i => bit (use i = true))) :
    Archive.Visible Γ (fun i => code (k := k i) (v i))
      (fun i => if use i then (xs i).map (fun g => (r i,t i,g)) else []) := by
  apply cases_word h
  · exact Word.congr ((line v r t hr ht hn xs w).reindex Subtype.val) fun i =>
      by simp only [ite_eq_left i.property]
  · exact Word.congr (Archive.none _ (id : Bits → Bits)) fun i =>
      by simp only [ite_eq_right i.property,List.map_nil]

end Schedule

end GI.LogSquared.FrameRAM
end
