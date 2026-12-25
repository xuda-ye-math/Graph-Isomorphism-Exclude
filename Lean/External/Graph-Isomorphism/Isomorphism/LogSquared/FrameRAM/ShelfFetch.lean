module

public import Isomorphism.LogSquared.FrameRAM.ShelfMatch

@[expose] public section

/-! # Read the first matching reply, including a saved negative answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

variable {c : α → Book}

variable (h : View Γ c) (g : ∀ i, (c i).H) (r t : ∀ i, Fin (c i).m)
    (hg : Scan.Table Γ (fun i => (c i).perm (g i))) (hr : Num Γ (fun i => (r i).val))
    (ht : Num Γ (fun i => (t i).val)) (hit : ∀ i, (c i).destination (g i) (r i) = t i)
include h hg hr ht hit

theorem View.fetchAt (use : ∀ i, (c i).P.run (r i) (t i)) :
    Word Γ (fun i => (c i).reply ((fetch (c i).D (c i).table (r i) (t i) (g i)).bind Prod.snd)) := by
  let m := fun i => (c i).table.length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test := (h.pull inc).matches (fun z => g z.1) (fun z => r z.1) (fun z => t z.1)
    (hg.liftFin m) (hr.liftFin m) (ht.liftFin m) (fun z => hit z.1)
    (fun z => (c z.1).table.get z.2) (fun _ => List.get_mem _ _) h.table.entries
  choose a ha using fun i => (c i).found (g i) (r i) (t i) (hit i) (use i)
  obtain ⟨j,hj,eq⟩ := find_some (l := fun i => (c i).table)
    (q := fun i => (c i).matchAt (g i) (r i) (t i)) h.table.count test ha
  apply (Replay.suffix (h.table.get j hj)).congr
  intro i
  have e : fetch (c i).D (c i).table (r i) (t i) (g i) = some (a i) := ha i
  rw [e,Option.bind_some,eq i,Book.code,Replay.rest_wrap]

end Shelf

end GI.LogSquared.FrameRAM
end
