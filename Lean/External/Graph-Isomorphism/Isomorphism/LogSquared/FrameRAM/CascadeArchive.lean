module

public import Isomorphism.LogSquared.FrameRAM.CascadeList

@[expose] public section

/-! # Series and roster encodings agree exactly -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Auxiliary.SingleExponential.Double
variable {ι : α → Type} (u : ∀ i, List (ι i)) (v : ∀ i, ι i → Bits)
    (f : α → Policy) (s : ∀ i, ι i → List Ticket)

theorem recordList (h : Num Γ (fun i => (u i).length))
    (k : Stage (Γ.bindFin fun i => (u i).length)
      (fun z => dialogue (f z.1) (s z.1 ((u z.1).get z.2)))
      (fun z => v z.1 ((u z.1).get z.2))) :
    Stage Γ (fun i => dialogue (f i) ((u i).flatMap (s i))) (fun i => book (u i) (v i)) := by
  apply weaken (vector h k)
  · intro i
    rw [flatten (f i) (fun j => s i ((u i).get j))]
    have a : (List.finRange (u i).length).map (u i).get = u i := by
      rw [← List.ofFn_eq_map,List.ofFn_get]
    exact congrArg (dialogue (f i))
      ((List.flatMap_map (f := (u i).get) (g := s i) (List.finRange (u i).length)).symm.trans
        (congrArg (List.flatMap (s i)) a))
  intro i
  simp only [series,book,List.map_id]
  have e := congrArg (List.map (v i)) (List.ofFn_get (u i))
  rw [List.map_ofFn] at e
  exact congrArg Replay.receipts e

theorem recordFin {n : α → ℕ} (v : ∀ i, Fin (n i) → Bits)
    (s : ∀ i, Fin (n i) → List Ticket) (h : Num Γ n)
    (k : Stage (Γ.bindFin n) (fun z => dialogue (f z.1) (s z.1 z.2)) (fun z => v z.1 z.2)) :
    Stage Γ (fun i => dialogue (f i) ((List.finRange (n i)).flatMap (s i)))
      (fun i => book (List.finRange (n i)) (v i)) := by
  apply weaken (vector h k) (fun i => flatten (f i) (s i) _)
  exact fun i => by simp only [series,book,List.map_id,List.ofFn_eq_map]
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
