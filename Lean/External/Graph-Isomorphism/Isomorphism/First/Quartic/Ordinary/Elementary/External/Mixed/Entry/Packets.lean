module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.List

@[expose] public section

/-!
# Packing the whole first stage and unpacking its ordered replies
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

namespace Hit

variable (u : Hit)

theorem responses_eq : u.z.calls.map Local.Task.reply = u.responses := by
  rw [u.calls,List.map_map]
  exact List.map_congr_left fun q _ => (u.response_eq q).symm

end Hit
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

namespace Ready

variable (h : Ready Γ u)
include h

theorem outgoing (op : UnitRAM.Serves) (budget : Budget) :
    Archive.Records Γ Address.mail (fun i => (u i).z.calls) := by
  let l := fun i => (u i).b.taskList
  let n := fun i => (l i).length
  have a := budget.jobs h.surface (h.surface.eligible op h.faithful)
  have w := Ready.send (u := u ∘ Sigma.fst) (h.liftFin n) op budget
    (fun z => (l z.1).get z.2) a.entries
  have e : Archive.Visible Γ (fun _ => Address.mail)
      (fun i => (l i).map (fun q => ((u i).child q).a)) :=
    Archive.map (f := fun _ => Address.mail) l (fun i q => ((u i).child q).a)
      a.count (w.congr fun _ => (Address.code _).symm)
  unfold Archive.Visible Archive.Records at e
  simp only [List.map_id] at e
  exact Archive.Records.congr (f := Address.mail)
    (xs := fun i => (l i).map (fun q => ((u i).child q).a)) e fun i => (u i).calls.symm

omit h in
theorem incoming (d : Archive.Records Γ Local.Task.reply (fun i => (u i).z.calls)) :
    Archive.Records Γ id (fun i => (u i).responses) := by
  unfold Archive.Records at *
  simp only [List.map_id]
  exact d.congr fun i => congrArg Replay.receipts (u i).responses_eq

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

