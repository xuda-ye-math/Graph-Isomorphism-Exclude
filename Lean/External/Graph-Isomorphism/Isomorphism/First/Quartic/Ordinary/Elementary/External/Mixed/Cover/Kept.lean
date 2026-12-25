module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Colors

@[expose] public section

/-!
# Discarded letters and the retained-slot embedding
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Colors

variable (h : Colors Γ a)
include h

theorem kept {I : ∀ i, Finset (board (a i)).X} (u : Shown Γ (board ∘ a) I) :
    Shown Γ (board ∘ a) (fun i => (a i).N.A.kept (I i)) := by
  let n := fun i => (board (a i)).n
  have H := h.liftFin n
  have c := H.row Sigma.snd (Num.finIndex Γ n)
  have l := H.letter Sigma.snd (Num.finIndex Γ n)
  have r := Shown.card (Γ := Γ.bindFin n) (A := fun z => board (a z.1))
    (I := fun z => fiber (a z.1) z.2 \ I z.1)
    (Shown.diff (Γ := Γ.bindFin n) (A := fun z => board (a z.1))
      (I := fun z => fiber (a z.1) z.2) (J := fun z => I z.1) c (u.liftFin n))
  have five : Num (Γ.bindFin n) (fun z => bit (5 ≤ (fiber (a z.1) z.2 \ I z.1).card)) :=
    ((Num.const _ 5).iteLe r (Num.const _ 1) (Num.const _ 0)).congr fun _ => by
      split
      · exact (bit_true ‹_›).symm
      · exact (bit_false ‹_›).symm
  have yes := Shown.atSlot (Γ := Γ.bindFin n) (A := fun z => board (a z.1))
    (I := fun z => I z.1) (u.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply Shown.make (A := board ∘ a) (I := fun i => (a i).N.A.kept (I i)) (Shown.size u)
  have f := bit_not (bit_and l (bit_not five))
  apply (bit_and (bit_not yes) f).congr
  intro z
  apply congrArg bit
  rw [(a z.1).N.A.mem_kept,not_and,not_not]
  rfl

theorem retained (j : ∀ i, (a i).Index)
    (u : Shown Γ (board ∘ a) (fun i => (a i).C.p.atRow (j i))) :
    Word Γ (fun i => EqualizerRAM.Child.retained (a i).N.R (a i).C.p (j i)) :=
  Cover.retained j (h.kept u)

end Colors

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

