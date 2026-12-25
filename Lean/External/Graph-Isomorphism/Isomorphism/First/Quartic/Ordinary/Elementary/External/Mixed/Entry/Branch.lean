module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Packets

@[expose] public section

/-!
# Branch replay with and without a successful alignment
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead

def Joined := ∀ {α : Type} {Γ : Formula.Context α} {u : α → Hit},
  Ready Γ u → Archive.Records Γ id (fun i => (u i).responses) →
    Word Γ (fun i => (u i).output)

def Route.selected (z : Route) (e : z.aim ≠ none) : Hit :=
  let p := z.aim.get (Option.isSome_iff_ne_none.mpr e)
  ⟨z,p.1,p.2,(Option.some_get _).symm⟩

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {z : α → Route}

namespace Positioned

variable (h : Positioned Γ z)
include h

theorem outgoing (op : UnitRAM.Serves) (budget : Budget) :
    Archive.Records Γ Address.mail (fun i => (z i).calls) := by
  unfold Archive.Records
  apply cases_word (h.missing op)
  · apply (Word.const _ (Replay.receipts [])).congr
    intro i
    dsimp only
    rw [(z i.val).empty i.property,List.map_nil]
  · let e := @Subtype.val α (fun i => (z i).aim ≠ none)
    let u := fun i => (z (e i)).selected i.property
    exact Ready.outgoing (u := u) (h.reindex e) op budget

theorem receive (op : UnitRAM.Serves) (join : Joined)
    (ans : Archive.Records Γ Local.Task.reply (fun i => (z i).calls)) :
    Word Γ (fun i => (z i).output) := by
  apply cases_word (h.missing op)
  · exact (Word.const _ [false]).congr fun i => ((z i.val).rejected i.property).symm
  · let e := @Subtype.val α (fun i => (z i).aim ≠ none)
    let u := fun i => (z (e i)).selected i.property
    have w := join (u := u) (h.reindex e) (Ready.incoming (u := u) (ans.reindex e))
    exact w.congr fun i => (u i).output_eq.symm

end Positioned

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

