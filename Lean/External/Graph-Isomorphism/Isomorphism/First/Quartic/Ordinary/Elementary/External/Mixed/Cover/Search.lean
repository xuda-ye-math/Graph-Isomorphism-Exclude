module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Input
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# The first passing seed in candidate order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Input

variable (h : Input Γ a)
include h

theorem passes {I : ∀ i, Finset (board (a i)).X} (v : Shown Γ (board ∘ a) I) :
    Num Γ (fun i => bit ((a i).N.passes (I i) = true)) := by
  have c := bit_eq_num (Shown.card v)
    (Cap.minimum h.count (Cap.fixed_power h.parameter 2))
  have w := Seed.limited_word (fun i => (a i).N.seedAction) I (fun i => (a i).act)
    (fun i => (a i).N.R.actual) h.width h.budget h.budget h.actual (sameImages (a := a) v)
  apply (bit_and c (bit_not (bit_isZero w.count))).congr
  intro i
  apply congrArg bit
  rw [List.length_map,(a i).N.passes_iff]
  exact propext (and_congr Iff.rfl (Seed.limited_ne ..))

theorem found (old : ∀ i, (a i).S.policy = none) (i : α) :
    ∃ B, (a i).N.search = some B := by
  have g := (h.good i).2
  rw [old i] at g
  exact (a i).N.found (fun T _ _ hs hn =>
    (g T hs hn).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (a i).z.property

theorem located (B : ∀ i, Finset (board (a i)).X)
    (hit : ∀ i, (a i).N.search = some (B i)) : Shown Γ (board ∘ a) B := by
  let l := fun i => (a i).N.candidates
  let n := fun i => (l i).length
  have p := (h.liftFin n).passes (I := fun z => (l z.1).get z.2)
    (Archive.Visible.entries h.candidates)
  obtain ⟨j,hj,e⟩ := find_some (l := l) (q := fun i => (a i).N.passes)
    (Archive.Visible.count h.candidates) p hit
  exact (Archive.Visible.get h.candidates j hj).congr fun i => congrArg _ (e i)

theorem trial (B : ∀ i, Finset (board (a i)).X)
    (hit : ∀ i, (a i).N.search = some (B i)) :
    PermList Γ (fun i => ((a i).N.trial (B i)).map (a i).act) :=
  Seed.stages (fun i => (a i).N.seedAction) B (fun i => (a i).act)
    (fun i => (a i).N.R.actual) h.width h.budget h.actual
    (fun i => (((a i).N.passes_iff _).mp (List.find?_some (hit i))).2)
    (sameImages (a := a) (h.located B hit))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

